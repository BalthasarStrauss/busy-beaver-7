(* SBC7_4152.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4152) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=1 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4152_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LA_0LE---_1LA1RG_1RE1LF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=- *)
Lemma sbc7_4152_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LG_1LE0RA_0LA---_1LE1LG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4152_02 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE0LD_1LA1RG_0LC0LE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4152_03 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE0RG_1LA---_0LC0LE_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4152_04 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE0RG_1LA---_0LC0LE_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4152_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE0RG_1LA---_0LC0LE_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4152_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE1RA_0LA0LF_0LG1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4152_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE1RF_1LA---_0LC0LG_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4152_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE1RF_1LA---_0LC0LG_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4152_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE1RF_1LA0LG_0LC0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4152_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE1RF_1LA0LG_0LC0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4152_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE1RF_1LA0LG_0LC0LE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4152_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE1RF_1LA0RG_0LC0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4152_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE1RF_1LA1LG_0LC0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_4152_14 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RE_1RE0RA_0LF0RG_0LC1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.
