(* SBC7_9515.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9515) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD0LG_0LA1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD0RG_0RA1LD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD0LG_0LA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD0RG_0RA1LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LB_0LG1LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RB_0RG1RF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LD_0LA1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RD_0RA1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LD_0LA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RD_0RA1LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_05 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RA1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LA1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RA1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RA1LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_11 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LA1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RA1LG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_12 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LG0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RG0LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_13 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LG0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RG0LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9515_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LG0RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RG0LC_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
