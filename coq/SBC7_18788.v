(* SBC7_18788.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18788) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18788_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LC_0LE0RA_0RA1LC_1RA0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18788_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LC_0LE0RA_0RA1LC_1RA0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18788_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LC_0LE0RD_0RA1LC_1RA0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18788_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LC_0LE0RD_0RA1LC_1RA0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18788_04 : ~halts (TM_from_str "1RB0LG_1LC0RG_---0LD_1RE0LA_0RF1LB_0LA1RD_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18788_05 : ~halts (TM_from_str "1RB0LG_1LC0RG_---0LD_1RE0LA_0RF1LB_0LG1RD_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18788_06 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LE0LD_0LB0RF_1RE0RF_1LC1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18788_07 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LE0LD_0LB0RF_1RF0RB_1RD1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18788_08 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LE0LD_0RE---_1RF1LB_0RB0LA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0RE0RD_0LE---_1LF1RB_0LB0RA_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18788_09 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LE0LD_0RE---_1RF1LB_0RB0LA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0RE0RD_0LE---_1LF1RB_0LB0RA_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18788_10 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LE0LD_0RE---_1RF1LB_0RB0LA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0RE0RD_0LE---_1LF1RB_0LB0RA_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18788_11 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LF0RD_1RB0RE_0LB---_1LA0RD_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0RF0LD_1LB0LE_0RB---_1RA0LD_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18788_12 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RE0LD_0LB1RB_---0LF_1RF0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18788_13 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RE0LD_1RC1LE_0LA1LF_0RB---_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0LE0RD_1LC1RE_0RA1RF_0LB---_0RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18788_14 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LA0RD_---1RE_1LF0RG_0LC1LF_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1RA0LD_---1LE_1RF0LG_0RC1RF_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
