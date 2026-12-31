(* SBC7_10277.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10277) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10277_00 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_1LE0LD_0LA0LF_1RC1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_1RE0RD_0RA0RF_1LC1RC_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_10277_01 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_1LE0LE_0RC0LF_0LE1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_1RE0RE_0LC0RF_0RE1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_10277_02 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_1LE0LE_0RC0LF_0LE1LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_1RE0RE_0LC0RF_0RE1RC_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10277_03 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_1LE0RF_0LA0RD_---0RC_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10277_04 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_1LE0RF_0RA0RD_---0RC_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10277_05 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10277_06 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RG_0LE---_0LF0LD_1RG1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LG_0RE---_0RF0RD_1LG1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10277_07 : ~halts (TM_from_str "1RB1LG_0RC0RC_1RD1LE_0LE---_1LF0LC_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10277_08 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD---_0LD1LE_1LF0LD_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10277_09 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD---_1LE0RA_1LF0LE_1RB0LD_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD---_1RE0LA_1RF0RE_1LB0RD_1LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10277_10 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD---_1LE0RA_1LF0LE_1RB0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD---_1RE0LA_1RF0RE_1LB0RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10277_11 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD---_1LE0RA_1LF0LE_1RB0LD_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD---_1RE0LA_1RF0RE_1LB0RD_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10277_12 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD---_1LE0RA_1LF0LE_1RB0LD_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD---_1RE0LA_1RF0RE_1LB0RD_1LG1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10277_13 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD---_1LE0RA_1LF0LE_1RG0LD_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD---_1RE0LA_1RF0RE_1LG0RD_1LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_10277_14 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD1LD_1RE---_1LF0RA_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.
