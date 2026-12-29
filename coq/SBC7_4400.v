(* SBC7_4400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_4400_00 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RG1LD_0LE---_0LF0RA_1LA1LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0LG1RD_0RE---_0RF0LA_1RA1RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4400_01 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RG1LD_0LE---_0LF0RG_1LA0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0LG1RD_0RE---_0RF0LG_1RA0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_4400_02 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RG1LD_0LE---_0LF0RG_1LA1LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0LG1RD_0RE---_0RF0LG_1RA1RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4400_03 : ~halts (TM_from_str "1RB0LG_1LB0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4400_04 : ~halts (TM_from_str "1RB0LG_1LB0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4400_05 : ~halts (TM_from_str "1RB0LG_1LB0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4400_06 : ~halts (TM_from_str "1RB0LG_1LB0RC_1LD0RD_0LE1RF_1RF1LC_0RC0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4400_07 : ~halts (TM_from_str "1RB0LG_1LB0RC_1LF1RD_0RE1LE_1LA0LD_1LE0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_1RF1LD_0LE1RE_1RA0RD_1RE0RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4400_08 : ~halts (TM_from_str "1RB0LG_1LB0RC_1LG0RD_1LE0LA_1RF1LD_---1RC_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_1RG0LD_1RE0RA_1LF1RD_---1LC_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_4400_09 : ~halts (TM_from_str "1RB0LG_1LB0RC_1LG1RD_0RE0RC_1LF1LB_1LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_1RG1LD_0LE0LC_1RF1RB_1RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4400_10 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1RC_0RE1RB_1LD1RF_0LA---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4400_11 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1RC_0RE1RB_1RF0LD_0LA---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4400_12 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1RC_0RE1RB_1RF0LG_0LA---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4400_13 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1RC_0RE1RB_1RF0LG_0LE---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4400_14 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1RC_0RE1RB_1RF0LG_0LG---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
