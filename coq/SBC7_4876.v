(* SBC7_4876.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4876) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4876_00 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LA_1LA0LE_1RB0LF_1LG1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RA_1RA0RE_1LB0RF_1RG1LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4876_01 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LA_1LE0LE_1RB0LF_1LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RA_1RE0RE_1LB0RF_1RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4876_02 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LA_1LE0LE_1RB0LF_1LG0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RA_1RE0RE_1LB0RF_1RG0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4876_03 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LA_1LE0LE_1RB0LF_1LG1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RA_1RE0RE_1LB0RF_1RG1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4876_04 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LF_1LA0LE_1RB0LF_1LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RF_1RA0RE_1LB0RF_1RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4876_05 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LF_1LE0LE_1RB0LF_1LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1RF_1RE0RE_1LB0RF_1RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4876_06 : ~halts (TM_from_str "1RB0RA_1RC0LE_0RD---_1LE0RG_0LF0LA_---1LG_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RE_0LD---_1RE0LG_0RF0RA_---1RG_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4876_07 : ~halts (TM_from_str "1RB0RA_1RC0LE_0RD0LG_1LE0RG_1LF0LA_---1RC_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RE_0LD0RG_1RE0LG_1RF0RA_---1LC_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4876_08 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0RG_1RA0LE_0LF0LF_1LD0RC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4876_09 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0RG_1RA0LE_0LF0LF_1LD0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4876_10 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD1LA_1LE1LB_1LF0LE_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD1RA_1RE1RB_1RF0RE_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4876_11 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RF_0LE0LE_1RG1LA_0RG1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4876_12 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RF_1RA1LE_0LC0RD_0LE1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4876_13 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RF_1RF0LE_1RG1LA_0RG1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4876_14 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RG_---1LE_1RA0LF_0LB0LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
