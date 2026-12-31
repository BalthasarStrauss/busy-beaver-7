(* SBC7_19300.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19300) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_00 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LG0RD_1RE1RE_1LA0RF_0LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_0RG0LD_1LE1LE_1RA0LF_0RA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_01 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0RD_0LG1RE_1LA0RF_0LA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0LD_0RG1LE_1RA0LF_0RA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_02 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0RD_0LG1RE_1LA0RF_0LA1LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0LD_0RG1LE_1RA0LF_0RA1RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_03 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0RD_0LG1RE_1LA0RF_0LA1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0LD_0RG1LE_1RA0LF_0RA1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_04 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0RD_0LG1RE_1LA0RF_0LA1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0LD_0RG1LE_1RA0LF_0RA1RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_05 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0RD_1LG1RE_1LA0RF_0LA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0LD_1RG1LE_1RA0LF_0RA1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_06 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0RD_1LG1RE_1LA0RF_0LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0LD_1RG1LE_1RA0LF_0RA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_07 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0RD_1LG1RE_1LA0RF_0LA1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0LD_1RG1LE_1RA0LF_0RA1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_08 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0RD_---1RE_1LA0RF_0LA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RG0LD_---1LE_1RA0LF_0RA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_09 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0RD_---1RE_1LA0RF_0LA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RG0LD_---1LE_1RA0LF_0RA1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_10 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0RD_---1RE_1LA0RF_0LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RG0LD_---1LE_1RA0LF_0RA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_11 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0RD_---1RE_1LA0RF_0LA1LB_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RG0LD_---1LE_1RA0LF_0RA1RB_1LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_12 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0RD_0RC1RE_1LA0RF_0LA1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RG0LD_0LC1LE_1RA0LF_0RA1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_13 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0RD_0RD1RE_1LA0RF_0LA1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RG0LD_0LD1LE_1RA0LF_0RA1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19300_14 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0RD_0RD1RE_1LA0RF_0LA1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RG0LD_0LD1LE_1RA0LF_0RA1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
