(* SBC7_3885.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3885) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3885_00 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1LE---_0RB0LA_0RD1RF_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3885_01 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1LE---_0RB0LA_0RD1RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3885_02 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1LE---_0RB0LA_1RD1RF_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3885_03 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1LE---_0RB0LA_1RD1RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3885_04 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1RD1LE_0RB0LA_0RC0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3885_05 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1RD1LE_0RB0LA_0RC0LF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3885_06 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1RE0LA_0RB1LD_0RC0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3885_07 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1RE0LA_0RB1LD_0RC0LF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3885_08 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1RE1LB_0RB1LA_1RB1LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3885_09 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RA_1RE1RA_0RB1LA_1RB1LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3885_10 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RE_0LE1RA_1RB1RC_0RB1LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3885_11 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD---_1LE0RA_0RB1LF_0LD0LB_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD---_1RE0LA_0LB1RF_0RD0RB_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3885_12 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD---_1LE0RA_0RB1LF_0LD0RF_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD---_1RE0LA_0LB1RF_0RD0LF_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3885_13 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD---_1LE0RA_0RB1LF_0LD1RD_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD---_1RE0LA_0LB1RF_0RD1LD_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3885_14 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD0LA_1LE0RA_0RC1LF_0LD0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD0RA_1RE0LA_0LC1RF_0RD0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
