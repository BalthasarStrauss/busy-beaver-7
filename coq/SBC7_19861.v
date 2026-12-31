(* SBC7_19861.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19861) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19861_00 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD1RE_1LE0LG_0LA0LE_0LB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1LD1LE_1RE0RG_0RA0RE_0RB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19861_01 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD1RE_1LE1RB_0LA0LE_0LB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1LD1LE_1RE1LB_0RA0RE_0RB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19861_02 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0LE_1RE1LD_0RF0RD_0LC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA0RE_1LE1RD_0LF0LD_0RC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=011010 d1a=- *)
Lemma sbc7_19861_03 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1RD_1LE0LC_0LA0RE_0LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA1LD_1RE0RC_0RA0LE_0RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19861_04 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD0LD_0RE1RG_1LF1RC_0LC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19861_05 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD---_1LA0RG_1LD0LB_0LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD---_1RA0LG_1RD0RB_0RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19861_06 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0RD_1LA0RG_1LD---_1LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD0LD_1RA0LG_1RD---_1RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19861_07 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0RD_1LA0RG_1LD---_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD0LD_1RA0LG_1RD---_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19861_08 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD1RE_1LA0RF_1LD1LF_1LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD1LE_1RA0LF_1RD1RF_1RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19861_09 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LB0RD_1LA0RG_1LD---_1LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1RB0LD_1RA0LG_1RD---_1RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19861_10 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LB0RD_1LA0RG_1LD---_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1RB0LD_1RA0LG_1RD---_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19861_11 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LB0RD_1LA0RG_1LD---_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1RB0LD_1RA0LG_1RD---_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19861_12 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_1LE1RB_0LA0LE_0LB0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD---_1RE1LB_0RA0RE_0RB0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19861_13 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_1LE1RB_0LA0LE_0LB0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD---_1RE1LB_0RA0RE_0RB0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19861_14 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_1LE1RB_0LA0LE_1RB0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD---_1RE1LB_0RA0RE_1LB0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
