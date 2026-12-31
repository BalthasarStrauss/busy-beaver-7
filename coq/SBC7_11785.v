(* SBC7_11785.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11785) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_11785_00 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LD0LB_1RE0LF_1LE0RA_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LC_1RD0RB_1LE0RF_1RE0LA_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_11785_01 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LD0LB_1RE0LF_1LE0RA_0LG0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LC_1RD0RB_1LE0RF_1RE0LA_0RG0RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_11785_02 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LD0LB_1RE0LF_1LE0RA_0LG0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LC_1RD0RB_1LE0RF_1RE0LA_0RG0LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_11785_03 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LD0LB_1RE0LF_1LE0RA_0LG1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LC_1RD0RB_1LE0RF_1RE0LA_0RG1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_11785_04 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LD0LB_1RE0LF_1LE0RA_1LG0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LC_1RD0RB_1LE0RF_1RE0LA_1RG0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_11785_05 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LD0LB_1RE0LF_1LE0RA_1LG0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LC_1RD0RB_1LE0RF_1RE0LA_1RG0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_11785_06 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE0LD_0LB0RD_1RF0RG_0LB1RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_11785_07 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE0LD_0LB0RD_1RF0RG_1LE1RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_11785_08 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE0LD_0LB0RF_1RF0RG_0LB1RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11785_09 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RD1RD_0RA1LE_1RA0LF_1LA0LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_11785_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_---0LD_1LE0LF_1RA0RE_0LB0LG_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_11785_11 : ~halts (TM_from_str "1RB1RE_1LC1RD_---0LD_1LE0LF_1RA0RE_0LB1LG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_11785_12 : ~halts (TM_from_str "1RB1RE_1LC1RD_---0LD_1LE0LF_1RA0RE_0LB1LG_1RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11785_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_0RG1LE_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11785_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RB1LE_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.
