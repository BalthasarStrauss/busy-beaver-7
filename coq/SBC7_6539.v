(* SBC7_6539.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6539) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6539_00 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RC1RD_1LE0RA_1LB1LF_1LD0LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_1LC1LD_1RE0LA_1RB1RF_1RD0RE_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6539_01 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RE0LD_1LC1LD_---0RF_1RA1RF_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_6539_02 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RF1LD_0LE0RF_0LC1LE_0RA0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_1LF1RD_0RE0LF_0RC1RE_0LA0LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_6539_03 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RF1LD_0LE0RF_0LC1LE_0RA0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_1LF1RD_0RE0LF_0RC1RE_0LA0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_6539_04 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RF1LD_0LE0RF_0LC1LE_0RA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_1LF1RD_0RE0LF_0RC1RE_0LA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_6539_05 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RF1LD_0LE0RG_0LC1LE_0RA---_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_1LF1RD_0RE0LG_0RC1RE_0LA---_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6539_06 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RE1LD_1LB0LB_0RF0LA_1RD1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6539_07 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RF1LD_1LE0RG_1LC0LB_1LC0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LC_1LF1RD_1RE0LG_1RC0RB_1RC0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6539_08 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RG0RD_0LE---_1LF0LC_0LB0LE_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6539_09 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RG0RD_0LE---_1LF0LC_1LA0LE_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6539_10 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RG1LD_1LA0LE_1LB0RF_0LB---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6539_11 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RG1LD_1LA0LE_1LD0RF_0LB---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6539_12 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RG1LD_1LE0LF_1RB---_1LB0LC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6539_13 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RG1LD_1LE0LF_1RB---_1LD0LC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6539_14 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RG1LD_1LE0LF_1RD---_1LB0LC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
