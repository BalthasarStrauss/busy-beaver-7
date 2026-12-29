(* SBC7_7281.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7281) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7281_00 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1RF_1RE0RB_1RF0LA_0LE0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7281_01 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1RF_1RE0RB_1RF0LA_0LE0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7281_02 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1RF_1RE0RB_1RF0LA_0LE1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7281_03 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1RF_1RE0RB_1RF0LA_0LF0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7281_04 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD0LE_0LE1LG_1RF0LC_0RA0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD0RE_0RE1RG_1LF0RC_0LA0RE_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7281_05 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD0LG_0LE0LD_0LF0LF_1RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD0RG_0RE0RD_0RF0RF_1LA1RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7281_06 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD0LG_0LE0LD_1RB0LF_1RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD0RG_0RE0RD_1LB0RF_1LA1RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7281_07 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD0RA_0LE0LG_1RB0LF_1LC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD0LA_0RE0RG_1LB0RF_1RC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7281_08 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD0RA_0LE0LG_1RB0LF_1LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD0LA_0RE0RG_1LB0RF_1RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7281_09 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD0RA_0LE0LG_1RB0LF_1LC1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD0LA_0RE0RG_1LB0RF_1RC1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7281_10 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1LD0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7281_11 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1LE_1LE1LF_1RB0RF_---0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1RE_1RE1RF_1LB0LF_---0RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7281_12 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1LE_1LE1LF_1RB1RF_---0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1RE_1RE1RF_1LB1LF_---0RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7281_13 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1LE_1LE1LF_1RB1RF_---0LG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1RE_1RE1RF_1LB1LF_---0RG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_7281_14 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1LG_1LE1LF_0LF0LC_1RA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1RG_1RE1RF_0RF0RC_1LA0RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.
