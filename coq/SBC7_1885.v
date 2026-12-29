(* SBC7_1885.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1885) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101010 d1=101000 d1a=1 *)
Lemma sbc7_1885_00 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD---_1LB1RF_0LA0LG_0RA0RD_1LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;0] [1;0;1;0;0;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1885_01 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD---_1LE0RA_0RG1LF_0LD0RB_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD---_1RE0LA_0LG1RF_0RD0LB_0LG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1885_02 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD---_1LE0RA_1RF1LF_0LD0RG_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD---_1RE0LA_1LF1RF_0RD0LG_1LD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1885_03 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LB_1LB1LE_0LA1RF_0RB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1885_04 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LB_1LB1RF_0LA1RG_0RA---_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1885_05 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LB_1LB1RF_0LA1RG_0RA---_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1885_06 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LB_1LB1RF_0LA1RG_1LE---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1885_07 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LB_1LE1RG_0LA1RF_0RB1LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1885_08 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LC_1LB1LE_0LA0RF_0RG1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1885_09 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LF_1LE0RA_0RF1LF_0LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD0RF_1RE0LA_0LF1RF_0RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_1885_10 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LG_1LB1RF_0LA0RA_1RA---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_1885_11 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LG_1LB1RF_0LA0RA_1RA---_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_1885_12 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LG_1LB1RF_0LA0RA_1RA---_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_1885_13 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LG_1LB1RF_0LA0RA_1RA---_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_1885_14 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LG_1LB1RF_0LA0RA_1RA---_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
