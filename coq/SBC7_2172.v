(* SBC7_2172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2172_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LB_1LE1RG_1RF1LE_0RD1RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2172_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LB_1RE0RB_1LA1LE_1RA1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2172_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LB_1RE0RG_0LF1LE_1RA1LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2172_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LB_1RE0RG_1LA1LE_1RA1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2172_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LC_0LE0RA_1RA1LC_0RD0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2172_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LC_0LE0RA_1RA1LC_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2172_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LC_0LE0RA_1RA1LC_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2172_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LC_0LE0RA_1RA1LC_0RD1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2172_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LC_0LE0RA_1RA1LC_0RD1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2172_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LC_0LE0RA_1RG1LC_0RD1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2172_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LD_0RE0LG_0LA0RB_1RC0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2172_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LD_0RE0LG_0LA0RB_1RC0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2172_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LD_0RE0LG_1LG0RB_1RC0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2172_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LD_1LE0LB_1RF1LE_1RG1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2172_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LD_1RE0LB_1RF1LE_1RG1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
