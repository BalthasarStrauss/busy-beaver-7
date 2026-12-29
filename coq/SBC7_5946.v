(* SBC7_5946.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5946) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5946_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LF_1RF0RD_0LG0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RF_1LF0LD_0RG0RA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5946_01 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LF_1RF0RG_1RB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RF_1LF0LG_1LB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5946_02 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LF_1RF1LE_0LG0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RF_1LF1RE_0RG0RA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5946_03 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LF_1RF1RA_0LG0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RF_1LF1LA_0RG0RA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5946_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LF_1RF1RA_0LG0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RF_1LF1LA_0RG0RA_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5946_05 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LF_1RF1RF_0LG0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RF_1LF1LF_0RG0RA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5946_06 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LF_1RF1RG_0LE0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RF_1LF1LG_0RE0RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5946_07 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LF_1RF1RG_1RB0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RF_1LF1LG_1LB0RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5946_08 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1LF1RG_0RE---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1RF1LG_0LE---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5946_09 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF0RD_1RB0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF0LD_1LB0RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5946_10 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF0RD_1RB0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF0LD_1LB0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5946_11 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF0RD_1RB1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF0LD_1LB1RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5946_12 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF0RD_1RB1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF0LD_1LB1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5946_13 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1LE_1RB0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1RE_1LB0RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5946_14 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1RA_0LE0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1LA_0RE0RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.
