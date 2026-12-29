(* SBC7_5543.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5543) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5543_00 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RF_0LE0LD_1RB1LD_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5543_01 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RF_0LE0LD_1RB1LD_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5543_02 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RF_0RE1LF_1LF1RC_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5543_03 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RF_1LE1RA_1RG0LF_0LE1LE_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5543_04 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD1RB_0RE0LE_0LG1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD1LB_0LE0RE_0RG1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5543_05 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD1RB_0RE0LF_0LA1LF_0LG---_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD1LB_0LE0RF_0RA1RF_0RG---_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5543_06 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD1RB_0RE0LF_0LA1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD1LB_0LE0RF_0RA1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5543_07 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD1RB_0RE0LF_0LG1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD1LB_0LE0RF_0RG1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5543_08 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD1RB_0RE0LG_0LF1LE_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD1LB_0LE0RG_0RF1RE_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5543_09 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1LD_1LE1RG_1RF0LC_1RC0RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_5543_10 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RA_1LE0RG_1LF0LC_1RD1LB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_5543_11 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RE_0LE---_1RG1LF_1RB0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_5543_12 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RE_0LE---_1RG1LF_1RB0RA_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_5543_13 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RE_0LE---_1RG1LF_1RB0RA_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5543_14 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD1RE_0LE0RG_1RG0RF_0LC---_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
