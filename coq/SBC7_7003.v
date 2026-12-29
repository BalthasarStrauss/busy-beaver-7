(* SBC7_7003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7003) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7003_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0LE_1LF0RB_0RD0LG_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_01 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0LE_1LF0RB_0RD0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7003_02 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0LE_1LF0RB_0RG0LG_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_03 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0LE_1LF0RB_0RG0LG_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_04 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0LE_1LF0RB_1RF0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_05 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0RE_1LF0RB_1RF0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_06 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0RG_1LF0RB_0RG1LD_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_07 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0RG_1LF0RB_0RG1LD_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_08 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0RG_1LF0RB_0RG1LD_1LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_09 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0RG_1LF0RB_1RF1LD_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_10 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0RG_1LF0RB_1RF1LD_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_11 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0RG_1LF0RB_1RF1LD_1LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_12 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA1LA_1LF0RB_0RG0LG_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_13 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA1LA_1LF0RB_1RF0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7003_14 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA1LF_1LF0RB_0RG0LG_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
