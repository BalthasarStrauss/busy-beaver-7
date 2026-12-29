(* SBC7_1420.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1420) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1420_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_0LE0LE_1RA1LC_1RD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1420_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_0LE0RC_1RA1LC_0RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1420_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_0LE0RC_1RA1LC_0RG0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1420_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_1RC0LE_1RA1LC_0RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1420_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_1RC0LE_1RA1LC_0RG0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1420_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_1RC0LE_1RA1LC_1LC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1420_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1LE1RA_0LF0RA_0LG---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1420_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1LE1RA_0LF0RG_0LG---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1420_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1LE1RF_0LF1RA_1RC1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1420_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LB1RD_1LB1RB_0LB1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_1RB1LD_1RB1LB_0RB1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1420_10 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD---_1RA0RF_1RG0LF_0RG1RD_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1420_11 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD---_1RA0RF_1RG0LF_0RG1RD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1420_12 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD---_1RA0RF_1RG0LF_0RG1RD_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1420_13 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD---_1RA1RG_1LF0LB_1RD1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1420_14 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD---_1RA1RG_1RF0LB_1RD1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
