(* SBC7_16253.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16253) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_00 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RG_0LA---_0LF1LD_0RA0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LG_0RA---_0RF1RD_0LA0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_01 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RG_0LA---_0LF1LD_0RA0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LG_0RA---_0RF1RD_0LA0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_02 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RG_0LA---_0LF1LG_0RA0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LG_0RA---_0RF1RG_0LA0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_03 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RG_0LA---_0LF1RF_1LC0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LG_0RA---_0RF1LF_1RC0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_04 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1LF_0LA0RA_0LB1LG_1RF0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1RF_0RA0LA_0RB1RG_1LF0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_05 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1LF_0LA0RD_0LB1LG_0RD0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1RF_0RA0LD_0RB1RG_0LD0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_06 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1LF_0LA1LF_0LB0RD_0RE---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1RF_0RA1RF_0RB0LD_0LE---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_07 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RB_0LA---_0LF0RG_0RC0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LB_0RA---_0RF0LG_0LC0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16253_08 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RB_0LA---_1LF0RC_0LA0LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LB_0RA---_1RF0LC_0RA0RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_09 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RB_0LA0LA_0LF0RC_1RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LB_0RA0RA_0RF0LC_1LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_10 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RB_0LA0RB_0LF0RD_1LA0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LB_0RA0LB_0RF0LD_1RA0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_11 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RB_0LA0RD_0LF---_1LC0LD_1LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LB_0RA0LD_0RF---_1RC0RD_1RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_12 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RB_0LA0RG_0LF0RD_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LB_0RA0LG_0RF0LD_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16253_13 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RB_0LA1LB_0LF0RD_0RC0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LB_0RA1RB_0RF0LD_0LC0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=111110 d1a=1 *)
Lemma sbc7_16253_14 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RE_0LA0LF_1RA1RD_0RE1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.
