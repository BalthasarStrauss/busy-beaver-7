(* SBC7_3731.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3731) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0LA_1RC1RD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_01 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0RA_0RC0LB_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0RA_0RC0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0RA_0RC1RD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0RE_0RC0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LB0LA_0RD0LB_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_06 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LB0LA_0RD0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0RA0LA_1RC1LD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0RE0LA_0RC0LB_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_1LD0LA_1RD0LB_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_10 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_1LD0LA_1RD0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_11 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_1LE0LA_1RC1RD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_12 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_1RB0LA_1RC0LB_---0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_1RB0LA_1RC0LE_---0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3731_14 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_1RC0LA_1RC0LD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
