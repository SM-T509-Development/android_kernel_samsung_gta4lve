#!/bin/sh 

pkg update -y
pkg install python python-pip make cmake clang dwarves llvm
pip install capstone pyelftools