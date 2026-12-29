(* SBC7_3644.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3644) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3644_00 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_1RF0LE_1LD0LC_0LF0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3644_01 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_1RF0LE_1LD0LE_0LF0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3644_02 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD---_1LA0LG_0LD0LF_1LG1LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD---_1RA0RG_0RD0RF_1RG1RF_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3644_03 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD---_1LA0LG_0LD1LF_1LG1RA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD---_1RA0RG_0RD1RF_1RG1LA_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_3644_04 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD0RB_1LE1RA_1RC1LF_---0LB_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD0LB_1RE1LA_1LC1RF_---0RB_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_3644_05 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD0RE_1LE1RA_1RC1LF_---0LB_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD0LE_1RE1LA_1LC1RF_---0RB_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3644_06 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD1LC_1LA0RC_1LF0RC_0LB1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD1RC_1RA0LC_1RF0LC_0RB1RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3644_07 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD1LF_1LA0LG_0LD0LC_1LG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD1RF_1RA0RG_0RD0RC_1RG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_3644_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LC1RD_1LE0RG_1LA1LF_0RB0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RC1LD_1RE0LG_1RA1RF_0LB0RA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3644_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LC1RD_1LE0RG_1LA1LF_1RB0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RC1LD_1RE0LG_1RA1RF_1LB0RA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3644_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LC1RD_1LE0RG_1LA1LF_1RB0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RC1LD_1RE0LG_1RA1RF_1LB0RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3644_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LC1RD_1LE1RG_1LA1LF_0RB0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RC1LD_1RE1LG_1RA1RF_0LB0RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3644_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LC1RD_1LE1RG_1LA1LF_1RB0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RC1LD_1RE1LG_1RA1RF_1LB0RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_3644_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_1LE1LA_1RB0LD_1LD1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_1RE1RA_1LB0RD_1RD1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_3644_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD---_1LE1RA_1LF0RA_0LG1LE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD---_1RE1LA_1RF0LA_0RG1RE_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
