(* SBC7_16425.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16425) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16425_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1RF0LG_0LF0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1LF0RG_0RF0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16425_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1RF0LG_0LF0RA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1LF0RG_0RF0LA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16425_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1RF0LG_0LG0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1LF0RG_0RG0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16425_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1RF0RA_0LG0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1LF0LA_0RG0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16425_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE0LE_1LA0LG_0LB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE0RE_1RA0RG_0RB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16425_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE1LB_1RB1RD_0LG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE1RB_1LB1LD_0RG---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16425_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE1LF_1RB0RD_0LG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE1RF_1LB0LD_0RG---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16425_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE1LF_1RB0RD_0LG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE1RF_1LB0LD_0RG---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16425_08 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA0RB_0LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA0LB_0RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16425_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA0RB_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA0LB_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16425_10 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA0RB_0LG---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA0LB_0RG---_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16425_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA0RB_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA0LB_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16425_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA0RB_0LG---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA0LB_0RG---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16425_13 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA0RB_0LG---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA0LB_0RG---_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16425_14 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA1LD_0LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA1RD_0RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.
