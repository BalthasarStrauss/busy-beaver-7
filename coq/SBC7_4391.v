(* SBC7_4391.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4391) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4391_00 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD1RE_1RE1LF_0RF0LA_1LC0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4391_01 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_1LE1RA_0LF---_0LA1LD_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4391_02 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_1LE1RA_0LF---_0LA1LD_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4391_03 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_1LE1RA_0LF---_0LA1LD_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4391_04 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_1LE1RA_0LF---_1RE0LA_0LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4391_05 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_1LE1RA_0LF---_1RE0LA_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_4391_06 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD1RB_1LD1LE_1LB1LF_0LE0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_0LD1LB_1RD1RE_1RB1RF_0RE0RA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_4391_07 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD1RB_1LD1LE_1RB1LF_0LE0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_0LD1LB_1RD1RE_1LB1RF_0RE0RA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4391_08 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0LF_0LE0RA_1RB1LC_0RA---_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0RF_0RE0LA_1LB1RC_0LA---_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4391_09 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0LG_1LE0RG_1LA0LF_0RD---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0RG_1RE0LG_1RA0RF_0LD---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4391_10 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0LG_1LE0RG_1LA1LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0RG_1RE0LG_1RA1RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4391_11 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD1LF_0LE0RA_1RB1LC_1RA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD1RF_0RE0LA_1LB1RC_1LA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4391_12 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD1LF_0LE0RA_1RB1LC_1RA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD1RF_0RE0LA_1LB1RC_1LA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4391_13 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD1LF_0LE0RA_1RB1LC_1RA---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD1RF_0RE0LA_1LB1RC_1LA---_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4391_14 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD1LF_0LE0RA_1RF1LC_0RG---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD1RF_0RE0LA_1LF1RC_0LG---_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
