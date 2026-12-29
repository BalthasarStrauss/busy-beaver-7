(* SBC7_5487.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5487) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5487_00 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5487_01 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5487_02 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5487_03 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5487_04 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5487_05 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD0LE_1LE1RG_0LF---_1RC0LC_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_5487_06 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD1LD_1RE1RG_0LF0LF_1LA1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5487_07 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD1LF_1RE1RG_0LF0LE_1RC1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=00 d1a=11 *)
Lemma sbc7_5487_08 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD1RA_0LE0LD_1LF0RA_1LE1LG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [0;0] [1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5487_09 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD1RG_1LE0LD_1LF---_0LA1LF_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5487_10 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD1RG_1LE0LD_1RF---_0LA1LF_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5487_11 : ~halts (TM_from_str "1RB0RC_1RC1RC_1LB0RD_0LE1RA_1RD1LF_---0LG_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5487_12 : ~halts (TM_from_str "1RB0RC_1RC1RC_1LD1RD_1RE0RA_1RG0LF_0LA1LF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5487_13 : ~halts (TM_from_str "1RB0RC_1RC1RC_1RD---_1LE1RE_0RA0LF_0LG1LE_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5487_14 : ~halts (TM_from_str "1RB0RC_1RC1RC_1RD---_1LE1RE_0RA0LF_0LG1RF_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
