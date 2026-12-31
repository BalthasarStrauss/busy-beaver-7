(* SBC7_14845.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14845) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_00 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0LG_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0RG_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_01 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB1LB_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB1RB_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_02 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RA_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LA_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14845_03 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RG_1RE0LF_1RA1LB_1RD1RC_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14845_04 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD0LB_0LA1RE_1LC0RF_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14845_05 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD0LB_0LA1RE_1LC0RF_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14845_06 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD0LB_0LA1RE_1LC0RF_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_07 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_08 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_09 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_10 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_11 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_12 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_13 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14845_14 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
