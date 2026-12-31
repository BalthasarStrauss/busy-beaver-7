(* SBC7_15108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15108_00 : ~halts (TM_from_str "1RB0RG_0LC1LE_1RE1LD_0LE0RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RE_1LE1RD_0RE0LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15108_01 : ~halts (TM_from_str "1RB0RG_0LC1LE_1RE1LD_1RC0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RE_1LE1RD_1LC0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15108_02 : ~halts (TM_from_str "1RB0RG_0LC1LF_0RD1LC_1LF1RE_1RF0LB_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15108_03 : ~halts (TM_from_str "1RB0RG_0LC1LF_0RG0LD_0LE---_1RF1LB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RF_0LG0RD_0RE---_1LF1RB_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15108_04 : ~halts (TM_from_str "1RB0RG_0LC1LF_1LA1RD_1RE0LE_0RC0RB_---0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15108_05 : ~halts (TM_from_str "1RB0RG_0LC1LF_1LA1RD_1RE0LE_0RC0RB_---0LD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15108_06 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RD0LD_0RE1LB_1LB1RC_0RE1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15108_07 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RD1LC_1RA0RE_0LF1LB_0RD---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_15108_08 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RE1LD_0LB0RE_0RA0RB_0LC1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RF_1LE1RD_0RB0LE_0LA0LB_0RC1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_15108_09 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RE1LD_0LB0RE_0RA0RF_0LC1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RF_1LE1RD_0RB0LE_0LA0LF_0RC1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_15108_10 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RE1LD_0LB0RE_0RA1RE_0LC1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RF_1LE1RD_0RB0LE_0LA1LE_0RC1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_15108_11 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RE1LD_0LB0RF_0RA1RB_0LC1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RF_1LE1RD_0RB0LF_0LA1LB_0RC1LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_15108_12 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RE1LD_0LB0RG_0RA---_0LC1RF_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RF_1LE1RD_0RB0LG_0LA---_0RC1LF_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15108_13 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RG0LD_0LE0RD_1RF1LB_1RG---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RF_1LG0RD_0RE0LD_1LF1RB_1LG---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15108_14 : ~halts (TM_from_str "1RB0RG_0LC1LG_---0RD_1LE1RA_1LF0LE_0RB0LD_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RG_---0LD_1RE1LA_1RF0RE_0LB0RD_1LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
