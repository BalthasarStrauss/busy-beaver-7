(* SBC7_14518.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14518) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14518_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_0LE0RA_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14518_01 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_0RG0RA_0RD0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14518_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RF0LD_1LE---_1RA0LG_0LA1LE_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1LF0RD_1RE---_1LA0RG_0RA1RE_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14518_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RF0LD_1LE---_1RB0LG_0LA1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1LF0RD_1RE---_1LB0RG_0RA1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14518_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RF0LD_1LE---_1RB0LG_0LA1LE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1LF0RD_1RE---_1LB0RG_0RA1RE_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14518_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RF0LD_1LE---_1RB0LG_0LA1LE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1LF0RD_1RE---_1LB0RG_0RA1RE_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14518_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RF0LD_1LE---_1RB0LG_0LA1LE_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1LF0RD_1RE---_1LB0RG_0RA1RE_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14518_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_0LE1RA_1RF0LG_0LB1RF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14518_08 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_0LE1RA_1RF0LG_0LB1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14518_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_0LE1RA_1RF0LG_1LB1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14518_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_0LE1RD_1RF0LG_1LB1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14518_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_0LE1RE_1RF0LG_0LB0RD_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14518_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_0LE1RE_1RF0LG_0LB1RF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14518_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_0LE1RE_1RF0LG_0LB1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14518_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_0LE1RE_1RF0LG_1LB1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
