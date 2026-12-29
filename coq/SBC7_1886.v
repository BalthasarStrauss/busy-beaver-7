(* SBC7_1886.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1886) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1886_00 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0LG_1LE0RA_0RF1LF_0LD0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD0RG_1RE0LA_0LF1RF_0RD0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1886_01 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0RF_1LB1LC_0LA0RA_0LE1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1886_02 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0RF_1LE0RA_1RG1LF_0LD1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD0LF_1RE0LA_1LG1RF_0RD1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1886_03 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0RG_1LE0RA_0RG1LF_0LD0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD0LG_1RE0LA_0LG1RF_0RD0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1886_04 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0RG_1LE0RA_1RF1LF_0LD0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD0LG_1RE0LA_1LF1RF_0RD0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1886_05 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0RG_1LE0RA_1RF1LF_0LD0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD0LG_1RE0LA_1LF1RF_0RD0LC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1886_06 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RD_1LB1RF_0LA1RG_0RA---_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1886_07 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RD_1LE1RG_0LA1RF_0RB1LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1886_08 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RE_1LB0LF_0LA0RA_1RA0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1886_09 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RE_1LB0LF_0LA0RA_1RG0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1886_10 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RE_1LB1LE_0LA0RF_0RG1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1886_11 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RE_1LB1LE_0LA0RF_1RB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1886_12 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RE_1LB1LF_0LA0RA_1RA0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1886_13 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RG_1LE0RA_1RF1LF_0LD0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD1LG_1RE0LA_1LF1RF_0RD0LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1886_14 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RG_1LE0RA_1RF1LF_0LD0RC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD1LG_1RE0LA_1LF1RF_0RD0LC_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
