(* SBC7_4875.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4875) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_4875_00 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1LA_0LF0LE_1LD---_1RB0LG_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1RA_0RF0RE_1RD---_1LB0RG_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_4875_01 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1LA_0LF0LE_1LD---_1RB0LG_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1RA_0RF0RE_1RD---_1LB0RG_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_4875_02 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1LF_1LG1RE_0RE1RF_1LC0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1RF_1RG1LE_0LE1LF_1RC0RA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_4875_03 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1LG_1LG1RE_0RF---_---1RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1RG_1RG1LE_0LF---_---1LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4875_04 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RE_1LC0LB_1RA0LF_0RG0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1LE_1RC0RB_1LA0RF_0LG0LF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4875_05 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RE_1LC0LB_1RA0LF_1RC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1LE_1RC0RB_1LA0RF_1LC0LG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4875_06 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RE_1LC0LB_1RA0RF_0LF0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1LE_1RC0RB_1LA0LF_0RF0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4875_07 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RE_1LC0LB_1RA1LF_1RC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1LE_1RC0RB_1LA1RF_1LC0LG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4875_08 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RF_0LE0LB_1LC---_1RA1LG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1LF_0RE0RB_1RC---_1LA1RG_0LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4875_09 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RF_1LE0LB_1LC---_1RA1LG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1LF_1RE0RB_1RC---_1LA1RG_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4875_10 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LC0RD_0RG1LE_0LF0LF_1RG1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4875_11 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LA_1LA0LE_1RB0LF_1LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RA_1RA0RE_1LB0RF_1RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4875_12 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LA_1LA0LE_1RB0LF_1LG0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RA_1RA0RE_1LB0RF_1RG0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4875_13 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LA_1LA0LE_1RB0LF_1LG1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RA_1RA0RE_1LB0RF_1RG1RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4875_14 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LA_1LA0LE_1RB0LF_1LG1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RA_1RA0RE_1LB0RF_1RG1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.
