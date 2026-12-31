(* SBC7_15972.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15972) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15972_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LF_0RG1RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RF_0LG1LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LF_1RG1LF_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RF_1LG1RF_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15972_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LF_1RG1RG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RF_1LG1LG_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LG_0LA0RD_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RG_0RA0LD_1LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LG_0LA0RF_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RG_0RA0LF_0LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LG_0LA0RF_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RG_0RA0LF_1LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LG_0LA0RF_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RG_0RA0LF_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LG_0LA0RF_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RG_0RA0LF_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LG_0LA1LB_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RG_0RA1RB_0LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LG_0LA1LB_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RG_0RA1RB_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LG_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RG_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LG_0LA1LG_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RG_0RA1RG_1LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1RF_0LA1LG_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1LF_0RA1RG_0LC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1RF_0LA1LG_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1LF_0RA1RG_0LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15972_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1RF_0LA1LG_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1LF_0RA1RG_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
