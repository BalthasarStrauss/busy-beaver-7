(* SBC7_4102.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4102) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4102_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD0LD_1LA---_0RA0RC_1LG0RE_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4102_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD1LB_1RE1LG_0RB0LF_0LD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD1RB_1LE1RG_0LB0RF_0RD0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4102_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD1LB_1RE1LG_0RB1LF_0LD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD1RB_1LE1RG_0LB1RF_0RD0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4102_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD1LB_1RE1LG_0RB1LF_0LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD1RB_1LE1RG_0LB1RF_0RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111 d1=100 d1a=- *)
Lemma sbc7_4102_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD1LD_1LA1LG_1RA0RA_0LD0RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD1RD_1RA1RG_1LA0LA_0RD0LA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;1] [1;0;0] [1;1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4102_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LA---_0RA0LE_1LG0RB_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4102_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LA---_0RA0RC_1LG0RE_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4102_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LF0LD_1LA---_0RA0LG_1LG0RE_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_4102_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LG0LD_1RA0LA_0RF1RA_0RB0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4102_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA---_0LF0LG_0LC0RA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA---_0RF0RG_0RC0LA_1RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4102_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA---_0LF0LG_0LC0RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA---_0RF0RG_0RC0LF_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4102_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA---_0LF0LG_0LC0RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA---_0RF0RG_0RC0LF_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4102_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA---_0LF0LG_0LC0RG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA---_0RF0RG_0RC0LG_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4102_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA---_0LF1LF_0LC0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA---_0RF1RF_0RC0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4102_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA---_0LF1LG_0LC0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA---_0RF1RG_0RC0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
