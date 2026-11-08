#include <linux/export.h>
#include <asm/atomic.h>
#define __ARM64_IN_ATOMIC_IMPL
#include <asm/atomic_ll_sc.h>

#define LL_SC_CMPXCHG_ALIAS(old_sfx, new_sfx)					\
	unsigned long __ll_sc___cmpxchg_case_##old_sfx(volatile void *ptr,	\
		unsigned long old, unsigned long new)				\
		__attribute__((alias("__ll_sc___cmpxchg_case_" #new_sfx)));	\
	EXPORT_SYMBOL(__ll_sc___cmpxchg_case_##old_sfx)

LL_SC_CMPXCHG_ALIAS(1, 8);
LL_SC_CMPXCHG_ALIAS(2, 16);
LL_SC_CMPXCHG_ALIAS(4, 32);
LL_SC_CMPXCHG_ALIAS(acq_1, acq_8);
LL_SC_CMPXCHG_ALIAS(acq_2, acq_16);
LL_SC_CMPXCHG_ALIAS(acq_4, acq_32);
LL_SC_CMPXCHG_ALIAS(rel_1, rel_8);
LL_SC_CMPXCHG_ALIAS(rel_2, rel_16);
LL_SC_CMPXCHG_ALIAS(rel_4, rel_32);
LL_SC_CMPXCHG_ALIAS(mb_1, mb_8);
LL_SC_CMPXCHG_ALIAS(mb_2, mb_16);
LL_SC_CMPXCHG_ALIAS(mb_4, mb_32);
