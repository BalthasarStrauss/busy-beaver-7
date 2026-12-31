(* SBC7_14248.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14248) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_00 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RF0LD_1RA1LG_---1RA_0LD0RD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LF0RD_1LA1RG_---1LA_0RD0LD_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_01 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RF0LD_1RA1LG_0LC0RE_0LD---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LF0RD_1LA1RG_0RC0LE_0RD---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_02 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RF0LD_1RA1LG_0LC0RE_0LD---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LF0RD_1LA1RG_0RC0LE_0RD---_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_03 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RF0LD_1RA1LG_0LC0RE_0LD---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LF0RD_1LA1RG_0RC0LE_0RD---_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_04 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RF0LD_1RA1LG_0LC0RE_0LD---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LF0RD_1LA1RG_0RC0LE_0RD---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14248_05 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RG0LD_1LA---_0LA1RE_1RG1LC_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14248_06 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RG0LD_1LA---_0LF1RF_0LC0RB_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LG0RD_1RA---_0RF1LF_0RC0LB_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_07 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RG0LD_1LA---_0LF1RF_0LC0RB_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LG0RD_1RA---_0RF1LF_0RC0LB_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_08 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RG0LD_1LA---_0RF1RF_0LC0RB_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LG0RD_1RA---_0LF1LF_0RC0LB_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_09 : ~halts (TM_from_str "1RB0LF_1LC1LE_1LG0LD_1RA1LG_---0RF_0LD0RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1RG0RD_1LA1RG_---0LF_0RD0LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_10 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RA0LD_1RA1LG_---0RF_0LD0RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LA0RD_1LA1RG_---0LF_0RD0LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_11 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RA0LD_1RA1LG_---1RA_0LD0RC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LA0RD_1LA1RG_---1LA_0RD0LC_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14248_12 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RE0LD_0RE1RG_0RA0RD_1LB0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14248_13 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RE0LD_1LA---_0LF1RF_0LC0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LE0RD_1RA---_0RF1LF_0RC0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14248_14 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RE0LD_1RA1LG_---0RF_0LD0RF_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LE0RD_1LA1RG_---0LF_0RD0LF_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
