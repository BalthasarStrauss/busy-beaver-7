(* SBC7_15857.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15857) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15857_00 : ~halts (TM_from_str "1RB1LE_0LC1LF_1LD1RD_0RE---_1LF0RG_0LA0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_1RD1LD_0LE---_1RF0LG_0RA0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15857_01 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RF1RD_0LA---_0LF0RB_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_1LF1LD_0RA---_0RF0LB_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15857_02 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RF1RD_0LA---_1RA0LF_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_1LF1LD_0RA---_1LA0RF_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15857_03 : ~halts (TM_from_str "1RB1LE_0LC1LG_0LA1RD_0RE0RF_1LC0RC_0LB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_0RA1LD_0LE0LF_1RC0LC_0RB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15857_04 : ~halts (TM_from_str "1RB1LE_0LC1LG_0RE1LD_0LE0RC_1RF0LB_1LA0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_0LE1RD_0RE0LC_1LF0RB_1RA0LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15857_05 : ~halts (TM_from_str "1RB1LE_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15857_06 : ~halts (TM_from_str "1RB1LE_0LC1LG_1LD1RD_0RE---_1LF0RG_0LA0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1RD1LD_0LE---_1RF0LG_0RA0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15857_07 : ~halts (TM_from_str "1RB1LE_0LC1LG_1LD1RD_0RE---_1LF0RG_0RB0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1RD1LD_0LE---_1RF0LG_0LB0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15857_08 : ~halts (TM_from_str "1RB1LE_0LC1LG_1LD1RD_0RE---_1LF0RG_1RB0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1RD1LD_0LE---_1RF0LG_1LB0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15857_09 : ~halts (TM_from_str "1RB1LE_0LC1LG_1LD1RD_0RE0RB_1LF1LG_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1RD1LD_0LE0LB_1RF1RG_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15857_10 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RD0RB_0RE---_1LF1RB_0LA0LD_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1LD0LB_0LE---_1RF1LB_0RA0RD_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15857_11 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RD0RB_0RE---_1LF1RB_0LA0LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1LD0LB_0LE---_1RF1LB_0RA0RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15857_12 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RD0RB_0RE---_1LF1RB_0RB0LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1LD0LB_0LE---_1RF1LB_0LB0RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15857_13 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LA1RD_1RE---_0LF0RG_1LA1RF_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15857_14 : ~halts (TM_from_str "1RB1LE_0LC1RB_0RE0RD_1RC1LA_0LF0LG_1LA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LB_0LE0LD_1LC1RA_0RF0RG_1RA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
