(* SBC7_7011.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7011) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_00 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LB_0LE---_1RA0LF_1LE0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_01 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LB_0LE---_1RA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7011_02 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_0LE---_1LA0LF_1LE0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7011_03 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_0LE---_1LA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_04 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_0RE1LA_0LF---_1LC0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_05 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_1LC0RE_0LF---_1LA0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_06 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_1LE0RA_1LA0LF_0RG---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_07 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_1LE0RA_1LA0LF_1LE---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7011_08 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_1LE0RA_1LA1LF_0RC---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_09 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_1LE0RA_1RA0LF_0RG---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_10 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_1LE0RA_1RA0LF_1LE---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_11 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_1LE0RA_1RA1LF_0RC---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_12 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_1RE1LF_0LD---_1LA0LD_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_13 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LD_1RE1LF_0LD---_1RA0LD_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7011_14 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_0LC---_1LF0RA_1LA0LE_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
