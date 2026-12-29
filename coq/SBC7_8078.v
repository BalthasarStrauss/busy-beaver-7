(* SBC7_8078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_8078_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_0LD0RA_1RE---_1LF0LC_0LG0LE_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8078_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_0LD0RA_1RE0LC_1LF0RG_1RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE0RG_0LA0LA_1RE1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE0RG_0LA0LA_1RE1RA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE0RG_0LA1LD_1LD1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE0RG_0LA1LD_1RE1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_06 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE0RG_0LA1LF_1LD1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_07 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE1RE_0LA0LA_1RG1RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_08 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE1RE_0LA0LA_1RG1RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE1RE_0LA0LA_1RG1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_10 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE1RE_0LA0LA_1RG1RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_11 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE1RE_0LA0LA_1RG1RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE1RE_0LA0LD_1RG1RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE1RE_0LA0LD_1RG1RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8078_14 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE1RE_0LA0LD_1RG1RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
