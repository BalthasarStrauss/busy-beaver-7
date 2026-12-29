(* SBC7_4818.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4818) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4818_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RG0LD_1LE1LF_1RB0RA_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LG0RD_1RE1RF_1LB0LA_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4818_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RG0LD_1LE1LF_1RB0RE_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LG0RD_1RE1RF_1LB0LE_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4818_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RG0LD_1LE1LF_1RB1LB_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LG0RD_1RE1RF_1LB1RB_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4818_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RG0LD_1RA1LE_0LG0LF_0RE0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LG0RD_1LA1RE_0RG0RF_0LE0RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4818_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RG0LD_1RA1LE_0LG0LF_1LD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LG0RD_1LA1RE_0RG0RF_1RD0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4818_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA0LD_1LE1LF_0LB0LA_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA0RD_1RE1RF_0RB0RA_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=01 d1a=01 *)
Lemma sbc7_4818_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0LE1LE_1RF0LC_0RG0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0RE1RE_1LF0RC_0LG0LA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C C (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [0;1] [1;1] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=01 d1a=01 *)
Lemma sbc7_4818_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0LE1LE_1RF0LC_0RG1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0RE1RE_1LF0RC_0LG1RB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C C (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [0;1] [1;1] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4818_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LD_1LA1LE_---0LF_1LB0LG_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RD_1RA1RE_---0RF_1RB0RG_1LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4818_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LD_1LA1LE_---0LF_1LD0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RD_1RA1RE_---0RF_1RD0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4818_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LD_1LA1LE_---0LF_1LG0LC_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RD_1RA1RE_---0RF_1RG0RC_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4818_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RA0LD_1LB1LE_---0LF_1LG0LC_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LA0RD_1RB1RE_---0RF_1RG0RC_1RG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4818_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LA1LE_0LG0LF_1LD0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LE0RD_1RA1RE_0RG0RF_1RD0RC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4818_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LA1LE_1LG0LF_1LD0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LE0RD_1RA1RE_1RG0RF_1RD0RC_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=10 d1a=1 *)
Lemma sbc7_4818_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE0LC_0LC0RF_0RG1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_1RE0RC_0RC0LF_0LG1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C C (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [1;0] [1;1] [1] [0;0] 15000%N. Qed.
