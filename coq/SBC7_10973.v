(* SBC7_10973.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10973) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10973_00 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA1RE_0RG0LF_0LD1LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10973_01 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA1RE_0RG0LF_0LD1LD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10973_02 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA1RE_0RG0LF_0RD1LD_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10973_03 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA1RE_0RG0LF_0RD1LD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10973_04 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA1RE_0RG0LF_0RD1LD_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10973_05 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA1RE_1RB0LF_0RG1LD_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10973_06 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_0LA0RE_0RC0LF_1LD---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10973_07 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_0LA0RE_0RC0LF_1LD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10973_08 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_0LA0RE_0RC0LF_1LD---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10973_09 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_0LA0RE_0RC0LF_1LD1RA_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10973_10 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_0LA0RE_0RC1LF_0RF0LC_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10973_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_0LA0RE_0RF0LF_1LD1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_10973_12 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LD_0LE0RA_0LF0LF_1LG0RA_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RD_0RE0LA_0RF0RF_1RG0LA_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_10973_13 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LD_0LE0RA_1RD0LF_1LG0RA_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RD_0RE0LA_1LD0RF_1RG0LA_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10973_14 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LD_0RE1LB_1LF1RG_0LC0RD_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
