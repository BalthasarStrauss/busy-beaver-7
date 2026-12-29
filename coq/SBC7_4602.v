(* SBC7_4602.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4602) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_00 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE---_1RB1LF_0LG0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE---_1LB1RF_0RG0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_01 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_02 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE---_1RB1LF_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE---_1LB1RF_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_03 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE---_1RB1LF_0LG1LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE---_1LB1RF_0RG1RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_04 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE---_1RB1LF_0LG1LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE---_1LB1RF_0RG1RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_05 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE---_1RB1LF_0LG1RB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE---_1LB1RF_0RG1LB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_06 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE0RF_1RB1LC_---0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE0LF_1LB1RC_---0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4602_07 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE1LC_1RB1LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE1RC_1LB1RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_08 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LE_0LE1RF_1RB1LC_---0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RE_0RE1LF_1LB1RC_---0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_09 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LF_0LE0RF_1RB1LC_1RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RF_0RE0LF_1LB1RC_1LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_10 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LF_0LE1RF_1RB1LC_1RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RF_0RE1LF_1LB1RC_1LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_11 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LF_0LE1RG_1RB1LC_1RB---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RF_0RE1LG_1LB1RC_1LB---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4602_12 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1LF_0LE1RG_1RB1LC_1RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1RF_0RE1LG_1LB1RC_1LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4602_13 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE---_1RB1LF_0LG0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE---_1LB1RF_0RG0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4602_14 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE---_1RB1LF_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE---_1LB1RF_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
