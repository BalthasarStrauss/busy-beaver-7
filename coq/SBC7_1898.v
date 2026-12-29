(* SBC7_1898.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1898) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1898_00 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RA_1LF---_0LA1LD_0LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1898_01 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RA_1LF---_0LA1LG_0LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1898_02 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RA_1LF---_0LA1LG_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1898_03 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RA_1LF---_0RF0LA_0LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1898_04 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RA_1LF---_0RF0LA_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1898_05 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RA_1LF---_0RF0LA_0LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1898_06 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RF_1LF---_0LA0LA_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1898_07 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RF_1LF---_0LA0LC_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1898_08 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RF_1LF---_0LA0LD_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1898_09 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RF_1LF---_0LA1LG_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1898_10 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1RE1RC_0LF1LB_0LA1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_1898_11 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD1LC_1LE1RG_0LF0LB_0LA---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_1898_12 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD1LC_1LE1RG_0LF0RD_0LA---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1898_13 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD1LE_1LB1RA_1LF---_0RG0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1898_14 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD1LE_1LB1RA_1LF0LG_0RE0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
