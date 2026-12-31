(* SBC7_13989.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13989) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13989_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG1RD_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13989_01 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RF0LG_0LB1RA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13989_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA1RG_0RC1LD_1RB1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13989_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA1RG_0RC1LD_1RB1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13989_04 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD---_1LA1LG_1RF0LF_1RD0LG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13989_05 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0LB_0LB0RG_0RF0LD_1LG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13989_06 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RA_1LA0RC_1LF1LD_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0LA_1RA0LC_1RF1RD_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13989_07 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1RE1RF_0LF0LB_1RG1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13989_08 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RG_1RE1RF_0LF0LB_1RG1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13989_09 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1LD_1LA0LF_1LD0RA_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1RD_1RA0RF_1RD0LA_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13989_10 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1LD_1LA0LF_1LD0RA_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1RD_1RA0RF_1RD0LA_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13989_11 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RD_0LB0RG_0RF0LD_1LG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13989_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RE_0LA---_0RF0LG_1LD1RA_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_13989_13 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RE_0LA---_0RF0LG_1LD1RA_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13989_14 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RE_0LA---_0RF0LG_1LD1RA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.
