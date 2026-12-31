(* SBC7_16464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_16464_00 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RA_1RE---_1LA0RF_1LB0RB_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F E [0] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_16464_01 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RA_1RE---_1LA0RF_1LB0RG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F E [0] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_02 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RC_0LA1LE_0LG1RA_---0LB_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD0LC_0RA1RE_0RG1LA_---0RB_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_03 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RC_0LA1LE_0RG1RA_---0LB_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD0LC_0RA1RE_0LG1LA_---0RB_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_04 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_---0RC_0LA0RE_0LB0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_---0LC_0RA0LE_0RB0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_05 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_---0RC_0LA0RE_0LB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_---0LC_0RA0LE_0RB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_06 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_---0RC_0LA0RE_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_---0LC_0RA0LE_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_07 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_---0RC_0LA0RE_0LB1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_---0LC_0RA0LE_0RB1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_08 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_---0RC_0LA0RE_0LB1RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_---0LC_0RA0LE_0RB1LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_09 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0LA0RC_0LA0RE_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0RA0LC_0RA0LE_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_10 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0LE0RC_0LA0RE_0LB0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0RE0LC_0RA0LE_0RB0LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_11 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0LE0RC_0LA0RE_0LB1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0RE0LC_0RA0LE_0RB1RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_12 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0LE0RC_0LA0RE_0LB1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0RE0LC_0RA0LE_0RB1LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_13 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0RC0RC_0LA0RE_0LB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0LC0LC_0RA0LE_0RB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16464_14 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0RC0RC_0LA0RE_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0LC0LC_0RA0LE_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
