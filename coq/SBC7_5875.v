(* SBC7_5875.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5875) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5875_00 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA1RG_0LC0RB_---0RD_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5875_01 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA1RG_0LC0RB_---0RE_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5875_02 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA1RG_0LC0RB_---1LC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5875_03 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA1RG_0LC0RB_---1LC_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5875_04 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA1RG_0LC1RD_0RC0RF_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5875_05 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RB_0LA1RG_0LF0LD_1LC0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LB_0RA1LG_0RF0RD_1RC0LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5875_06 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RD_1LE0RG_1RF0LC_1RB1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5875_07 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RG_0LA0RB_1LF0LC_0RE---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5875_08 : ~halts (TM_from_str "1RB0RE_0RC1LG_0LD1RD_0RE0RF_0LF0RB_1LG---_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5875_09 : ~halts (TM_from_str "1RB0RE_0RC1LG_0LD1RD_0RE0RF_0LF0RB_1LG---_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=110100 d1a=1 *)
Lemma sbc7_5875_10 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD0RA_0LE1LC_1RB0LF_1LC1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD0LA_0RE1RC_1LB0RF_1RC1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_5875_11 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD0RA_0LE1LC_1RB0LF_1LC1LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD0LA_0RE1RC_1LB0RF_1RC1RB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5875_12 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA0LF_1LF---_0RF0LC_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5875_13 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA0LF_1LF---_0RF0LC_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5875_14 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA0LF_1LF0RB_0RF0LC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
