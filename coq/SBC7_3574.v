(* SBC7_3574.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3574) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3574_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD1LD_1LA0RG_1LD1RF_0LF0RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD1RD_1RA0LG_1RD1LF_0RF0LA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3574_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF0LD_1LA---_1LC1RG_0RD1RD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF0RD_1RA---_1RC1LG_0LD1LD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3574_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF0LD_1LA1RG_1LD1RF_0RG0RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF0RD_1RA1LG_1RD1LF_0LG0LA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3574_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF0LD_1RE0RG_0RC0RG_1RA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3574_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF0LD_1RE1LC_0RC0RG_1RA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3574_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF0RD_0LA1LE_0LF1RG_1RG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF0LD_0RA1RE_0RF1LG_1LG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3574_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF1LD_1LA0LD_1LD1RF_0RG0RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF1RD_1RA0RD_1RD1LF_0LG0LA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_3574_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF1LD_1LA1RF_1LG1RC_---0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF1RD_1RA1LF_1RG1LC_---0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_3574_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF1LD_1LA1RF_1LG1RC_---0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF1RD_1RA1LF_1RG1LC_---0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3574_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF1RD_0LA0LC_0LF1LG_1RG1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF1LD_0RA0RC_0RF1RG_1LG1RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3574_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LG1LD_0RE---_0LG1RF_0RB0LA_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RG1RD_0LE---_0RG1LF_0LB0RA_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3574_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA---_0LC1LF_0LG---_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA---_0RC1RF_0RG---_0LG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3574_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA---_0LC1LF_1LG1RB_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA---_0RC1RF_1RG1LB_0LG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3574_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA---_0LC1LF_1RE0LG_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA---_0RC1RF_1LE0RG_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3574_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA---_0LC1LF_1RE0LG_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA---_0RC1RF_1LE0RG_0LG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
