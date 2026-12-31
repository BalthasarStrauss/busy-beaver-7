(* SBC7_19287.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19287) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_00 : ~halts (TM_from_str "1RB1LA_0LC0LF_0LG0RD_1RE1LA_1LD0RF_0LA1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_0RG0LD_1LE1RA_1RD0LF_0RA1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_01 : ~halts (TM_from_str "1RB1LA_0LC0LF_0LG0RD_1RE1LB_1LA0RD_0LA1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_0RG0LD_1LE1RB_1RA0LD_0RA1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_02 : ~halts (TM_from_str "1RB1LA_0LC0LF_0LG0RD_1RE1RA_1LD0RF_0LA1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_0RG0LD_1LE1LA_1RD0LF_0RA1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19287_03 : ~halts (TM_from_str "1RB1LA_0LC0LF_0LG1LD_1LE---_1RF1LB_0RA0RG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_0RG1RD_1RE---_1LF1RB_0LA0LG_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_04 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE---_1LA0RF_0LA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE---_1RA0LF_0RA1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_05 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE---_1LA0RF_0LA1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE---_1RA0LF_0RA1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_06 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE---_1LA0RF_0LA1LB_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE---_1RA0LF_0RA1RB_0LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_07 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE0RD_1LA0RF_0LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE0LD_1RA0LF_0RA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_08 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE0RE_1LA0RD_0LA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE0LE_1RA0LD_0RA1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_09 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE0RE_1LA0RD_0LA1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE0LE_1RA0LD_0RA1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_10 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE0RF_1LA0RF_0LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE0LF_1RA0LF_0RA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_11 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE1LA_1LD0RF_0LA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE1RA_1RD0LF_0RA1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_12 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE1LA_1LD0RF_0LA1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE1RA_1RD0LF_0RA1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_13 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE1LB_1LA0RD_0LA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE1RB_1RA0LD_0RA1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19287_14 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE1LB_1LA0RD_0LA1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE1RB_1RA0LD_0RA1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
