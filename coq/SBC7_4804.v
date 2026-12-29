(* SBC7_4804.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4804) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4804_00 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_0RF0RC_1RC0LB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4804_01 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_1RF0RC_0LB0LB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4804_02 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_1RF0RC_0LB0LG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4804_03 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_1RF0RC_0RB0LB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4804_04 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_1RF0RC_0RB0LF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4804_05 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_1RF0RC_1LF0LB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4804_06 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_1RF0RC_1LG0LB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4804_07 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_1RF0RC_1RC0LB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4804_08 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE0RG_1RF0LF_0LC0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE0LG_1LF0RF_0RC0LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4804_09 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RA_1RA0LF_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LA_1LA0RF_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4804_10 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RA_1RA0LF_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LA_1LA0RF_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4804_11 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RA_1RA0LF_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LA_1LA0RF_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4804_12 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RA_1RA0LF_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LA_1LA0RF_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4804_13 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RA_1RA0LF_0LC1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LA_1LA0RF_0RC1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4804_14 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RA_1RB0LF_0LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LA_1LB0RF_0RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
