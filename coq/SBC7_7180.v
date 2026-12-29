(* SBC7_7180.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7180) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7180_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA---_1RG0LE_1RF1LE_0LB0RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_01 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA0LF_0RE0RB_1RF0LC_1LE0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7180_02 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA1RA_0RF0RE_1LF---_0LG0RA_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_7180_03 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LB0RB_0RE0LD_1LF0RG_0LA---_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;1;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_04 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_0RA0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_05 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_0RA0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_06 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_0RA0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_07 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_1LA0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_08 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_1LA0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_09 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_1LA0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_10 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_1RA0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_11 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_1RA0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_12 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_1RD0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_13 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_1RD0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7180_14 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1LA_1RD0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
