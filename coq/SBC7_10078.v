(* SBC7_10078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10078_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1LE0RG_1LA---_0RG0LE_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10078_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1LE0RG_1LA---_1LC0LE_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10078_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1LE0RG_1LA---_1LC0LE_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10078_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1LE0RG_1LA---_1LC0LE_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10078_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1LE0RG_1LA---_1LC0LE_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10078_05 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1LE1RA_0LA0RG_0LC1RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10078_06 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1RE1RA_0LA---_1LG1RG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_10078_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1RE1RA_0LA---_1LG1RG_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10078_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1RE1RA_0LA0LA_1LE0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10078_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1RE1RA_0LF---_1LG1RG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10078_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1RE1RA_1LA---_1LG1RG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10078_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1RE1RA_1LD---_1LG1RG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10078_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1RE1RA_1LF---_1LG1RG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_10078_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1RE1RA_1LF---_1LG1RG_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10078_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RF_1LE---_1LA0LA_0RG0RG_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
