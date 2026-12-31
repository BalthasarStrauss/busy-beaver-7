(* SBC7_10082.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10082) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10082_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RA_1RB0RE_0LA1LE_0RF0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10082_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RC_0LG0LE_1RC1LF_0LA---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10082_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RC_0LG0LE_1RC1RF_0LA---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10082_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RD_1RB0RE_0LA1LE_0RF0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10082_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1RB1LE_0LC0LF_0RE---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10082_05 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1RB1LE_0LC0LF_0RE---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10082_06 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1RB1LE_0LC0LF_0RE---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10082_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1RB1LE_0LC0LF_0RE---_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10082_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1RB1LE_0LC1LF_0RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10082_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1RB1LE_0LC1LF_0RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10082_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LA_0LE---_1RG1LA_1RE0LF_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_10082_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LE_1LC0RG_0LD0LA_0RC0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_10082_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LE_1LC0RG_0LD0LA_0RC1LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_10082_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LE_1LC0RG_0LD0LA_0RC1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_10082_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LE_1LC0RG_0LD0LA_0RF0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.
