(* SBC7_13596.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13596) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_00 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD1LF_1LE0LF_1RB0RC_0LB0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_13596_01 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD1LF_1RE---_1LA1LG_0RB0LE_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_13596_02 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD1LF_1RE---_1LA1LG_0RB0LE_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13596_03 : ~halts (TM_from_str "1RB0LD_0LB0RC_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_04 : ~halts (TM_from_str "1RB0LD_0LB0RC_0RD---_1LE1RF_0LF0RA_1RG1RD_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_05 : ~halts (TM_from_str "1RB0LD_0LB0RC_0RD0LE_1LE1RF_0LF0RA_1RC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_06 : ~halts (TM_from_str "1RB0LD_0LB0RC_0RD0LG_1LE1RF_0LF0RA_1RC1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_07 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_0LE---_0RF1LG_1LA0RF_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_0RE---_0LF1RG_1RA0LF_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_08 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_0LE---_0RF1LG_1LA0RF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_0RE---_0LF1RG_1RA0LF_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_09 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1LE_0LE---_0RF1LG_1LA0RF_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1RE_0RE---_0LF1RG_1RA0LF_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_10 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1LE_0LE---_0RF1LG_1LA0RF_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1RE_0RE---_0LF1RG_1RA0LF_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_11 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1LE_0LE---_0RF1LG_1LA0RF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1RE_0RE---_0LF1RG_1RA0LF_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_12 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1LE_0LE---_0RF1LG_1LA0RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1RE_0RE---_0LF1RG_1RA0LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_13 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1LE_0LE1RG_0RF1LC_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1RE_0RE1LG_0LF1RC_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13596_14 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1LF_0LE1RF_1RC1LG_---0RG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1RF_0RE1LF_1LC1RG_---0LG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
