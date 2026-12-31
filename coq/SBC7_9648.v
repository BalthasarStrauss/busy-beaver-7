(* SBC7_9648.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9648) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_00 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_0LB0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_02 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_0LB0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_03 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_0LB0RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_04 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_1LD0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_1LD0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_1LD0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_1LD0RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_08 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_1LE0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_09 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_1LE0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_1RD0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_11 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_1RD0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_1RD0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LD0LF_1RD0RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9648_14 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_1LC0LF_0LB0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
