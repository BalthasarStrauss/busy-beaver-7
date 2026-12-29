(* SBC7_7019.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7019) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_00 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_0RG1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_01 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_02 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_04 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_05 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_06 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_07 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_08 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_09 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_10 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_11 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_12 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7019_13 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7019_14 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_1RG1LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
