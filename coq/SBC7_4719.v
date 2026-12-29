(* SBC7_4719.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4719) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_1LF1LG_0RE1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_1RF1RG_0LE1LC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_1LF1LG_0RE1RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_1RF1RG_0LE1LC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_1LF1LG_1LD1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_1RF1RG_1RD1LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_1LF1LG_1LD1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_1RF1RG_1RD1LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_1LF1LG_1RE1RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_1RF1RG_1LE1LC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_1RF---_0LF1LG_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_1LF---_0RF1RG_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0RE_0LF1LE_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0LE_0RF1RE_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0RE_1LG1LF_0LE---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0LE_1RG1RF_0RE---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA1LE_0RE0LF_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA1RE_0LE0RF_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA1LE_0RF---_1LG0LF_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA1RE_0LF---_1RG0RF_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA1LE_1RE0LF_---1LG_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA1RE_1LE0RF_---1RG_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA1RE_1LG1LF_---0LE_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA1LE_1RG1RF_---0RE_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RB0LE_0LF---_1RG0LC_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LB0RE_0RF---_1LG0RC_1RG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RB0LE_0LF0LG_0RB0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LB0RE_0RF0RG_0LB0RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4719_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RB0LE_0LF0LG_0RB0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LB0RE_0RF0RG_0LB0RC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
