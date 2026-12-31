(* SBC7_18549.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18549) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_00 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RB_1LD0LE_1RG1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RB_1LD0LG_1RA0LC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_02 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RB_1LD0LG_1RA0LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RB_1LD0LG_1RA0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RB_1LD0LG_1RA1RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RB_1LD1LC_1RG1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RB_1LD1LC_1RG1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RB_1LD1LE_1RG1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RG_1LD0LC_1RA1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_09 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RG_1LD0LE_1RA1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_10 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LA---_1LF0LC_0LA0RB_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_11 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LA---_1LF0LC_0LA0RB_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_12 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LA---_1LF0LC_0LA0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18549_13 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LA---_1LF0LC_0LA0RB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_18549_14 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LA---_1LF0LC_0LG0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
