(* SBC7_4387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_00 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_1LE---_0LA0RB_0LA0RE_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_01 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_1LE---_0LA0RB_0LA0RE_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_02 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_1LE---_0LF0RB_0LA0RE_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_03 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_1LE---_0RA0RB_0LA0RE_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_04 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_1LE---_0RB0RB_0LA0RE_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_05 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_1LE---_0RB0RB_0LA0RE_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_06 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_1LE---_1LA0RB_0LA0RE_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_07 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_1LE---_1LF0RB_0LA0RE_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4387_08 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RB_0LE0LD_1LB1LC_0LA1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1LB_0RE0RD_1RB1RC_0RA1LF_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4387_09 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RB_0LE0LD_1LB1LC_0LA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1LB_0RE0RD_1RB1RC_0RA1LF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4387_10 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RB_0LE0LE_0RF1LC_1RA0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1LB_0RE0RE_0LF1RC_1LA0RA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4387_11 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RB_0LE0LE_0RF1LC_1RC0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1LB_0RE0RE_0LF1RC_1LC0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_12 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RB_0LE0RA_1LB1LC_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1LB_0RE0LA_1RB1RC_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_13 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RB_0LE0RA_1LB1LC_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1LB_0RE0LA_1RB1RC_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4387_14 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RB_0LE1RA_1LB1LC_0LA0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1LB_0RE1LA_1RB1RC_0RA0LC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
