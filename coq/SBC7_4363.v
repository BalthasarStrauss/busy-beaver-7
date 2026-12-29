(* SBC7_4363.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4363) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4363_00 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RB_0RE0RA_1LD0LF_1LA---_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4363_01 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RG_0LE0LE_1RG1LF_0LD---_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4363_02 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RG_0LE0LE_1RG1LF_0LD---_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4363_03 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RG_0LE0LE_1RG1LF_0LD---_1LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_4363_04 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RG_0LE0RF_1RG1LF_0LD---_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4363_05 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RG_0LE0RF_1RG1LF_0LD---_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_4363_06 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RG_0LE0RF_1RG1LF_0LD---_1LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4363_07 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RG_1RE0LF_0LD---_1RG1LE_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4363_08 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RG_1RE0LF_0LD---_1RG1LE_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4363_09 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RG_1RE0LF_0LD---_1RG1LE_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4363_10 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LA_1RE0RA_1RF0LC_0LE---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4363_11 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LF_1RE0RA_0LF0LF_1LB1LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4363_12 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1RA_1LE0LA_1RF1RE_1LD---_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4363_13 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1RA_1RE0LA_1RF1RE_1LD---_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4363_14 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1RA_1RE0LA_1RF1RG_1LD---_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
