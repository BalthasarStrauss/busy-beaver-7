(* SBC7_13678.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13678) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13678_00 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA---_0LA1RE_1LA1RF_0RA0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13678_01 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA---_0LA1RE_1LA1RF_0RA0RG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13678_02 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA---_0LA1RE_1LA1RF_0RA0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13678_03 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE0LG_0LA1LE_0RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE0RG_0RA1RE_0LG0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13678_04 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_0RG0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_0LG0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13678_05 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_0RG0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_0LG0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13678_06 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_1RG0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_1LG0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13678_07 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RG_1LE1LF_0RD1LE_0LA---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LG_1RE1RF_0LD1RE_0RA---_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13678_08 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RG_1LE1LF_0RD1LE_0LA---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LG_1RE1RF_0LD1RE_0RA---_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13678_09 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RG_1LE1LF_0RD1LE_0LA---_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LG_1RE1RF_0LD1RE_0RA---_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13678_10 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RG_1LE1LF_0RD1LE_0LA---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LG_1RE1RF_0LD1RE_0RA---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13678_11 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RG_1LE1LF_0RD1LE_0LA---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LG_1RE1RF_0LD1RE_0RA---_1LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13678_12 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RE_0LA1RC_0RA0RF_---0RG_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13678_13 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RE_0LA1RC_0RA0RF_---0RG_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13678_14 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RE_0LA1RC_0RA0RF_---0RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
