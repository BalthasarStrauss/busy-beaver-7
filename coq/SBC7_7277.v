(* SBC7_7277.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7277) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7277_00 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0LG_1RE0RF_0LA0RE_1LE1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_7277_01 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RA_0LD1LE_1LF---_0LG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0LA_0RD1RE_1RF---_0RG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_7277_02 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RA_0LE---_1LF1LE_0LG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0LA_0RE---_1RF1RE_0RG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7277_03 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RE_1LE0LG_1RD1LA_---1LD_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0LE_1RE0RG_1LD1RA_---1RD_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7277_04 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RE_1LE0RC_1RB1LA_---1LG_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0LE_1RE0LC_1LB1RA_---1RG_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7277_05 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RG_0RE0RA_1LA0LD_---1LG_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7277_06 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RG_0RE0RA_1LA1LA_---1LG_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7277_07 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RG_0RE0RA_1LA1RE_---1LG_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7277_08 : ~halts (TM_from_str "1RB1LB_0RC0LG_0LD0RB_1RE1LF_0RF0LA_1LC1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_0RD0LB_1LE1RF_0LF0RA_1RC1LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7277_09 : ~halts (TM_from_str "1RB1LB_0RC0LG_0LD1RC_1LE0RA_1RA1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_0RD1LC_1RE0LA_1LA1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7277_10 : ~halts (TM_from_str "1RB1LB_0RC0LG_0LD1RC_1LE0RG_1RA1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_0RD1LC_1RE0LG_1LA1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7277_11 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0LA_1RD1RE_1LF0RB_---0LG_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7277_12 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0LA_1RE1RF_---1RF_1LB0RB_0LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7277_13 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0LA_1RE1RF_---1RF_1LB0RB_0LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7277_14 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0LF_0LE0RB_1RF1LC_0RA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0RF_0RE0LB_1LF1RC_0LA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
