(* SBC7_4799.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4799) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_00 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE0RA_0LF---_1RC1LF_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_01 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE0RA_0LF---_1RC1LF_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_02 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE0RG_0LF---_1RC0RG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_03 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE0RG_0LF---_1RC1RB_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE0RG_1LF---_1RA1RC_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_05 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RB_0LF---_1RC0RG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RB_0LF---_1RC0RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_07 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RB_0LF---_1RC1RB_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RB_0LF---_1RC1RB_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_09 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RB_0LF---_1RC1RB_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_10 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RB_0LF---_1RC1RB_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4799_11 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RB_0LF---_1RC1RF_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4799_12 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RB_0LF---_1RC1RF_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4799_13 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RB_0LF---_1RC1RF_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4799_14 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RB_1LF---_1RA0LD_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
