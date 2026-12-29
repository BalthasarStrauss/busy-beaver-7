(* SBC7_7004.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7004) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA1LF_1LF0RB_1RF0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7004_01 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LE1RB_0LF1RG_1LG0LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_02 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LB_0LE---_0LF0RB_1LG0RA_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_03 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LB_0LE---_0LF0RB_1LG0RA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_04 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_0LE---_0LF0RB_1LG0RA_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_05 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_0LE---_0LF0RB_1LG0RA_1LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_06 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_0LE---_0LF0RB_1LG0RA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_07 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_0LE---_0LF0RB_1LG0RA_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_08 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_1LA0LE_1LC0RB_1RD0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_09 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_1LA0LE_1LC0RB_1RD0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_10 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_1LA0LE_1LC0RB_1RD1LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_11 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_1LA0LG_1LC0RB_1RD0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_12 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_1LA1RG_1LC0RB_1RD0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_13 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0RD_0LE---_0LF0RB_1LG0RA_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7004_14 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0RD_0LE---_0LF0RB_1LG0RA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
