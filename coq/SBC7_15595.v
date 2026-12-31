(* SBC7_15595.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15595) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_00 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_01 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_02 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_03 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_04 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_05 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_06 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_07 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_08 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_09 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_10 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_11 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_12 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_13 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15595_14 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
