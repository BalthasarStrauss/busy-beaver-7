(* SBC7_128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_128_00 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RB_1LF0LE_1LD0RC_1RB0LG_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_128_01 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RB_1RF0LE_1LD0RC_0LG1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_128_02 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RC_0LB1LE_1LF0LD_0RG0LG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LC_0RB1RE_1RF0RD_0LG0RG_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_128_03 : ~halts (TM_from_str "1RB---_1RC1RF_0LC0LD_1RA1LE_0LD1LE_0RB0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_128_04 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LD_1RE1LD_1RA0LF_0RA0RG_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_128_05 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_0LE1LD_1RA1LD_0RB0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_128_06 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RE_1LG0LE_1LD0RF_1RE1RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_128_07 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LD_1RD1LE_1RB0LC_1RE1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_128_08 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LF_1LE1RG_0LB0RC_1LE1RA_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_128_09 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RB_1RE0RA_0LF0LF_1LG1RF_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_128_10 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RD_0RE1RD_1LA0RC_1LB0LG_1LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_128_11 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RE_1RG0LE_1LD0RF_1RE1RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_128_12 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1LD_1RF0LE_0LC1RC_0RF1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_128_13 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RG_0LE0LE_1LC1LF_1RB1LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_128_14 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RE_1LE1RD_0LF0LD_0RA0RB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
