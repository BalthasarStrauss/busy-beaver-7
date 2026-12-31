(* SBC7_15640.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15640) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15640_00 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD0LD_1LE0RE_1RF0LC_0LE1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RD0RD_1RE0LE_1LF0RC_0RE1LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15640_01 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD0RA_0LE---_1RF0LF_0RA0LF_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15640_02 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD0RA_0LE---_1RF0LF_0RA0RB_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15640_03 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD0RA_0LE---_1RF0LF_0RA1RB_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15640_04 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD0RD_1LA0RE_0LF0RF_0LD---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RD0LD_1RA0LE_0RF0LF_0RD---_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15640_05 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD0RD_1LA0RE_0LF0RF_0LD---_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RD0LD_1RA0LE_0RF0LF_0RD---_1LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15640_06 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD1RD_1LA0RE_0RF0LC_1LA0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RD1LD_1RA0LE_0LF0RC_1RA0RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15640_07 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE0RD_---1LC_0LF0RA_1LA0LE_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RE0LD_---1RC_0RF0LA_1RA0RE_1LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15640_08 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE0RD_---1LC_0LF0RA_1LA0LE_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RE0LD_---1RC_0RF0LA_1RA0RE_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15640_09 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE0RD_---1LC_0LF0RA_1LA0LE_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RE0LD_---1RC_0RF0LA_1RA0RE_1LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15640_10 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE0RD_---1LC_0LF0RA_1LA0LE_1RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RE0LD_---1RC_0RF0LA_1RA0RE_1LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15640_11 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE1LD_1LE---_1RF1LE_1RB0RA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15640_12 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE1RD_---1LE_0LF0RA_1LA0LE_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RE1LD_---1RE_0RF0LA_1RA0RE_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15640_13 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE1RD_---1LE_0LF0RA_1LA0LE_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RE1LD_---1RE_0RF0LA_1RA0RE_1LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15640_14 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LF0RD_---0RE_0LC0RC_1LA0RE_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RF0LD_---0LE_0RC0LC_1RA0LE_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
