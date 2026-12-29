(* SBC7_2725.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2725) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RC0LD_1LE0RA_1LA0LF_1RG---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LC0RD_1RE0LA_1RA0RF_1LG---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_01 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RC0LD_1LE0RA_1LA1LF_0RF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LC0RD_1RE0LA_1RA1RF_0LF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RC0LD_1LE0RA_1LA1LF_0RG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LC0RD_1RE0LA_1RA1RF_0LG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_03 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RC0LD_1LE0RA_1LA1LF_1RF0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LC0RD_1RE0LA_1RA1RF_1LF0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_04 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RC0LD_1LE0RA_1RF0LF_0LA1LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LC0RD_1RE0LA_1LF0RF_0RA1RG_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_05 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RC0LD_1LE1RF_1LA0LG_0LF0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LC0RD_1RE1LF_1RA0RG_0RF0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_06 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RC0LD_1RE0RA_0LE1LF_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LC0RD_1LE0LA_0RE1RF_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_07 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RE0LD_1LE0LG_1LA0LF_0LA0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LE0RD_1RE0RG_1RA0RF_0RA0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2725_08 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RE0LD_1LE0LG_1LA0LF_0LC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LE0RD_1RE0RG_1RA0RF_0RC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2725_09 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RE0LD_1LE1LG_1LA0LF_0LC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LE0RD_1RE1RG_1RA0RF_0RC0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_10 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RE0LD_1LE1RG_1RB0LF_1LD0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LE0RD_1RE1LG_1LB0RF_1RD0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_11 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RE0LD_1LE1RG_1RB0LF_1LD0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LE0RD_1RE1LG_1LB0RF_1RD0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_12 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RF0LD_1LE0RA_1LA0LF_0LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LF0RD_1RE0LA_1RA0RF_0RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2725_13 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RF0LD_1LE0RA_1LA0LG_1LA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LF0RD_1RE0LA_1RA0RG_1RA0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2725_14 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RF0LD_1LE0RA_1LA0LG_1LC0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_1LF0RD_1RE0LA_1RA0RG_1RC0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
