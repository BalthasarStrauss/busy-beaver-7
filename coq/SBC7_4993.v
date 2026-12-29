(* SBC7_4993.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4993) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_00 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LC_1LE---_0LF1LE_1RA0RB_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_01 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LC_1LE---_0LF1LE_1RA0RB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_02 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LC_1LE---_0LF1LE_1RA1RG_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4993_03 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LC_1LE---_0LF1LE_1RF1RG_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_04 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LC_1RE---_0LF1LE_1RA0RB_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_05 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LC_1RE---_0LF1LE_1RA0RB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4993_06 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1RE_0LE0RA_1RB0LF_0RC1LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4993_07 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1RE_0LE0RA_1RB0LF_0RC1LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4993_08 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1RE_0LE0RB_1RF0LF_0RC1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_09 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RC_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_10 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RC_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_11 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RC_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_12 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_13 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LC_0LE---_0LF1LE_1RA1RB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4993_14 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LC_0LE---_0LF1LE_1RA1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
