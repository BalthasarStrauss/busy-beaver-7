(* SBC7_15110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_15110_00 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RF1LD_0LE0RF_0LC1LB_0RA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_1LF1RD_0RE0LF_0RC1RB_0LA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_15110_01 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RF1LD_0LE0RG_0LC1LB_0RA---_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_1LF1RD_0RE0LG_0RC1RB_0LA---_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_15110_02 : ~halts (TM_from_str "1RB0RG_0LC1RC_0RF1LD_1LE0RB_1LF1LG_1RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LC_0LF1RD_1RE0LB_1RF1RG_1LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_15110_03 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LF0RD_0RE0RA_1LD1RC_1LA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15110_04 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LF1RD_0LE0RA_1RC0LE_1LE1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15110_05 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RG0RD_0LE---_1LF0RF_0LB0LE_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15110_06 : ~halts (TM_from_str "1RB0RG_0LC1RD_1LD0RD_0RE0LF_1LB1RA_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15110_07 : ~halts (TM_from_str "1RB0RG_0LC1RD_1LE0RD_1LB1RF_1RB0LC_0RE0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_15110_08 : ~halts (TM_from_str "1RB0RG_0LC1RD_1RA1LB_0RE1LD_1RA0RF_0RB0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E B [0] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15110_09 : ~halts (TM_from_str "1RB0RG_0LC1RD_1RE0RD_1LC1RA_1RD1LF_0LC0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15110_10 : ~halts (TM_from_str "1RB0RG_0LC1RE_0LD1LC_1RA1RE_0RF0RA_0RC0LA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15110_11 : ~halts (TM_from_str "1RB0RG_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RA0LA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15110_12 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD0LD_0RB1LG_0RF0LD_1RD---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LE_1RD0RD_0LB1RG_0LF0RD_1LD---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15110_13 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD0LD_0RB1LG_0RF0RG_1RD---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LE_1RD0RD_0LB1RG_0LF0LG_1LD---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15110_14 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD0LD_0RB1LG_0RF1RB_1RD---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LE_1RD0RD_0LB1RG_0LF1LB_1LD---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
