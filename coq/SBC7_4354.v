(* SBC7_4354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_00 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE0RA_1RB1LC_---0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE0LA_1LB1RC_---0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_01 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE0RA_1RB1LC_---0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE0LA_1LB1RC_---0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_02 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE0RA_1RB1LC_---1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE0LA_1LB1RC_---1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_03 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE0RA_1RB1LC_0LE0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE0LA_1LB1RC_0RE0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_04 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE0RA_1RB1LC_0LE0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE0LA_1LB1RC_0RE0LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_05 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE0RA_1RB1LC_1RB0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE0LA_1LB1RC_1LB0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_06 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE0RA_1RF1LC_0RC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE0LA_1LF1RC_0LC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_07 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE1LE_0RF1LC_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE1RE_0LF1RC_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_08 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE1RA_1RB1LC_---0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE1LA_1LB1RC_---0LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_09 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE1RA_1RB1LC_0LE0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE1LA_1LB1RC_0RE0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_10 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE1RA_1RF1LC_0RC0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE1LA_1LF1RC_0LC0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4354_11 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LF_0LE1RA_1RB1LC_1RB0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RF_0RE1LA_1LB1RC_1LB0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4354_12 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1RA_0LE1LB_1RB1LD_---0RG_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4354_13 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1RA_0LE1LB_1RB1LD_---0RG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4354_14 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1RA_0LE1LB_1RB1LD_---0RG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
