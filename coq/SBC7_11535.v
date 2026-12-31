(* SBC7_11535.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11535) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11535_00 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA1LE_1RG0LF_1LB0RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA1RE_1LG0RF_1RB0LC_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11535_01 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA1LG_1RG0LF_1LB0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA1RG_1LG0RF_1RB0LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11535_02 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA---_0RF0LA_1RC0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11535_03 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA---_0RF0LB_1RC0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11535_04 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA---_0RF0LC_1RC0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11535_05 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA---_0RF0RA_1RC0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11535_06 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA---_0RF0RF_1RC0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11535_07 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA---_1LA0RF_1RC0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11535_08 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA0LC_0RF1RD_0RG0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11535_09 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA0LC_0RF1RD_1RG0RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11535_10 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA0LE_0RF1RD_0RG0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11535_11 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA0LF_0RF0RG_1RC0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11535_12 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA0LF_0RF0RG_1RC0RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11535_13 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA0LF_0RF0RG_1RC0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11535_14 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA0LF_0RF0RG_1RC0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
