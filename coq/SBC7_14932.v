(* SBC7_14932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14932_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RA1LD_1LB1LF_0LF1LA_0LD0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LA1RD_1RB1RF_0RF1RA_0RD0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14932_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RA1RD_1LF0LB_1LD1RG_---1RB_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14932_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RB0LD_1LC1RB_1LF1RG_---1LD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14932_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RB0LD_1LC1RD_1LF1RG_---1RE_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14932_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RE0LD_1LA---_0LF1LG_0LC0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LE0RD_1RA---_0RF1RG_0RC0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14932_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RE0LD_1LA---_0LF1LG_0LC0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LE0RD_1RA---_0RF1RG_0RC0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14932_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RE0LD_1LA---_0LF1LG_0LC0RA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LE0RD_1RA---_0RF1RG_0RC0LA_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14932_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RE0LD_1LA---_0LF1LG_0LC0RA_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LE0RD_1RA---_0RF1RG_0RC0LA_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14932_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14932_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14932_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14932_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_---0LD_1LE0LF_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14932_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_---0LD_1LE1LA_0RD0LG_1RA0LB_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [0] [1;0] [0] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14932_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_---0LD_1LE1LA_0RD0LG_1RA1RA_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [0] [1;0] [0] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14932_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LA0LD_1LE0RC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
