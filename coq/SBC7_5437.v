(* SBC7_5437.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5437) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5437_00 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RF_0LE0RA_0LA1LE_1RG0RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5437_01 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RF_0LE0RA_0LA1LE_1RG0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_5437_02 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RG_0LE1RD_0LA0LF_1RA0LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5437_03 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LE_0LC---_0RA1LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=- *)
Lemma sbc7_5437_04 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LE_0LC---_1RA1LF_0RC1LG_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_5437_05 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LE_0LC---_1RA1LF_1LE0LG_1LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=111 *)
Lemma sbc7_5437_06 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LE_0LC---_1RA1LF_1LE1LG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_5437_07 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LE_0LC---_1RA1LF_1LE1LG_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_5437_08 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LE_0LC---_1RA1LF_1RF1LG_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=- *)
Lemma sbc7_5437_09 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LE_1LC---_1RA1LF_0RC1LG_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5437_10 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LG_1LE1RB_1RA1LF_0LD0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5437_11 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LG_1LE1RB_1RA1LF_0LD0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5437_12 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD1LE_0RE0LB_0LF0LD_1LG---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5437_13 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD1LG_1LE1RB_1RA1LF_0LD0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_5437_14 : ~halts (TM_from_str "1RB0RC_1RC0RB_0LD0RA_1LG1RE_1LF---_0RD0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.
