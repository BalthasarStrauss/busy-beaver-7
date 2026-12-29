(* SBC7_5493.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5493) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5493_00 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5493_01 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5493_02 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5493_03 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5493_04 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5493_05 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5493_06 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5493_07 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5493_08 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0RB_1RE---_0LF0RA_1LG0LF_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5493_09 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD1LG_1LE1RB_0LF---_1RC0LC_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5493_10 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD1LG_1LE1RB_0LF---_1RC0LC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5493_11 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD1LG_1LE1RB_0LF---_1RC0LC_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5493_12 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD1LG_1LE1RF_0LF---_1RC0LC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=10 d1a=11 *)
Lemma sbc7_5493_13 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD1RA_0LE0LD_1LF0LA_0LG1LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;0] [1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=00 d1a=11 *)
Lemma sbc7_5493_14 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD1RA_0LE0LD_1LF0RA_1LE1LG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [0;0] [1;1] [1;1] [1] 15000%N. Qed.
