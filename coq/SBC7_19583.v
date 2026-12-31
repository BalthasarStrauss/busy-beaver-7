(* SBC7_19583.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19583) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19583_00 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA1RG_0LE0LF_---0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19583_01 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA1RG_0LF0RG_---0LE_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19583_02 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RA1LF_1LG0LA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LA1RF_1RG0RA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19583_03 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RA1LF_1LG0LA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LA1RF_1RG0RA_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19583_04 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RA1LF_1LG0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LA1RF_1RG0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19583_05 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RA1LF_1LG0LA_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LA1RF_1RG0RA_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19583_06 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RA1LF_1LG0LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LA1RF_1RG0RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19583_07 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RA1LF_1LG0LA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LA1RF_1RG0RA_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19583_08 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RA1LF_1LG0LA_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LA1RF_1RG0RA_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19583_09 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RA1LF_1LG0LA_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LA1RF_1RG0RA_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19583_10 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RG1LF_1LG0LA_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LG1RF_1RG0RA_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19583_11 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RG1LF_1LG0LA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LG1RF_1RG0RA_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19583_12 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RE_0LA0LG_0RF0LA_1RC0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0000 d1a=0011 *)
Lemma sbc7_19583_13 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD---_1LE0LD_1LA1LF_1RD0RG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD---_1RE0RD_1RA1RF_1LD0LG_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;1;0;0] [0;0;0;0] [1;0;1;0] [0;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19583_14 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA0LD_0LB0LA_0RG---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
