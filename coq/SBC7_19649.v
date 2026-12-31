(* SBC7_19649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19649_00 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LA1RD_0RB0LG_1LC1RF_0RE1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RA1LD_0LB0RG_1RC1LF_0LE1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19649_01 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_1LA1LD_1LF0RC_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA0LD_1RA1RD_1RF0LC_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19649_02 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_1LA1LF_1LF0RC_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA0LD_1RA1RF_1RF0LC_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19649_03 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_1LA1LG_1LF0RC_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RA0LD_1RA1RG_1RF0LC_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19649_04 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LD0RC_1RB0LF_1LF0RC_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RD0LC_1LB0RF_1RF0LC_0RA1LG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19649_05 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LG0RD_1LA1RF_0LF1LF_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_1RG0LD_1RA1LF_0RF1RF_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19649_06 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA0LD_0RE0RF_0LC0LG_1RD1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RA0RD_0LE0LF_0RC0RG_1LD1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19649_07 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0RA_0LC0LG_1RC1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19649_08 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0RA_0LC0LG_1RC1LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19649_09 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0RA_0LC1LG_1RC1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19649_10 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0RA_0LC1LG_1RC1LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19649_11 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0RA_0LC1LG_1RC1LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19649_12 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0RA_0RF0LG_1RC1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19649_13 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0RA_0RF1LG_1RC1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19649_14 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0RA_0RF1LG_1RC1LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
