#include <linux/module.h>
#include <linux/kernel.h>

#ifndef CONFIG_CC_STACKPROTECTOR
unsigned long __stack_chk_guard __read_mostly = 0x595e9fbd94fda766UL;
EXPORT_SYMBOL(__stack_chk_guard);

void __stack_chk_fail(void)
{
	panic("stack-protector: kernel stack is corrupted in: %pB",
	      __builtin_return_address(0));
}
EXPORT_SYMBOL(__stack_chk_fail);
#endif
