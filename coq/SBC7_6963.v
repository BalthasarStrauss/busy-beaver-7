(* SBC7_6963.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6963) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6963_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1RF_1LE0LB_0RA1LC_1LD1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD1LF_1RE0RB_0LA1RC_1RD1RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6963_01 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LE_1LE1LF_0RA0RF_---0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RE_1RE1RF_0LA0LF_---0RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6963_02 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LE_1LE1LF_0RA1RF_---0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RE_1RE1RF_0LA1LF_---0RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6963_03 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LE_1LE1LF_0RA1RF_---0LG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RE_1RE1RF_0LA1LF_---0RG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6963_04 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LE_1LE1LF_1RB0RF_---0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RE_1RE1RF_1LB0LF_---0RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6963_05 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LE_1LE1LF_1RB0RF_---0LG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RE_1RE1RF_1LB0LF_---0RG_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6963_06 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LE_1LE1LF_1RB1RF_---0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RE_1RE1RF_1LB1LF_---0RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6963_07 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LE_1LE1LF_1RB1RF_---0LG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RE_1RE1RF_1LB1LF_---0RG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6963_08 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LG_0LE1LF_0LF0LC_1RA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RG_0RE1RF_0RF0RC_1LA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6963_09 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LG_1LE1LF_0LF0LC_1RA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RG_1RE1RF_0RF0RC_1LA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6963_10 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LG_1RD1LE_1RA0LF_0LE0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RG_1LD1RE_1LA0RF_0RE0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6963_11 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LG_1RD1LE_1RD0LF_0LE0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RG_1LD1RE_1LD0RF_0RE0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6963_12 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LG_1RD1LE_1RD0LF_0LE0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RG_1LD1RE_1LD0RF_0RE0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_6963_13 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD0RE_1LE0LF_0RA0LB_1LC1LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_6963_14 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD0RE_1LE0LF_0RA1RD_1LC1LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
