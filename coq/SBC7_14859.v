(* SBC7_14859.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14859) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_14859_00 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LE_0LC---_1LF1RB_1LA1LG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B E [0] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14859_01 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LE_1LC1RG_0RF1RD_0LD---_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14859_02 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LG_0LE1RA_---1RF_0LC0RA_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14859_03 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LG_1RE1RA_0LF1RB_---0LC_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_14859_04 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD0RA_1RA---_0LF0LF_1LG1LC_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14859_05 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1LF_0LA0LF_0LC---_0RG0RE_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14859_06 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LF_0LC---_0RG1LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14859_07 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LF_0LC---_0RG1LF_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14859_08 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LF_0LC---_0RG1LF_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14859_09 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LF_0LC---_0RG1RC_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14859_10 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LF_0LC---_0RG1RD_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14859_11 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LF_0LC1LF_0RG1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14859_12 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LF_1LF---_0RG1RD_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14859_13 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LG_1LF---_0RF0LC_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14859_14 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0RF_0LC---_0LG0LF_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
