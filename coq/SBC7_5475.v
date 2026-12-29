(* SBC7_5475.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5475) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_00 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1LG_1LE1RB_0LB1RF_0LB0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_01 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1LG_1LE1RB_0LB1RF_0LE0RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_02 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1LG_1LE1RB_0LB1RF_0RD0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_03 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1LG_1LE1RF_0LB1LC_1RC0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_04 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1RE_1LE1RG_0LB1RF_0LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_05 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1RF_1LE1RG_0LB0LA_0LF0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_06 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1RF_1LE1RG_0LB0LA_0LG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_07 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1RF_1LE1RG_0LB1LB_0LF0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_08 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1RF_1RE1RG_0LB1LB_0LF0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_09 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1RG_1RE1RF_0LB1LC_0RA0LG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_10 : ~halts (TM_from_str "1RB0RC_1RC1LE_1RD1LG_0LE0LG_0LB0RF_1LE0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_11 : ~halts (TM_from_str "1RB0RC_1RC1LE_1RD1LG_0LE0LG_0LB1RF_1LF0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_12 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD---_0LE0RG_1LF0RE_1RD0LE_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_13 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD---_0LE0RG_1LF0RE_1RD0LE_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5475_14 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG0RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG0LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
