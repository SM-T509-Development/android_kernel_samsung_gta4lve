#!/bin/sh

apt update -y
apt install python3 python3-pip python-is-python3 build-essential cmake dwarves llvm
pip install capstone pyelftools
