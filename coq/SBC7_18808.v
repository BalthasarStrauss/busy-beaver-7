(* SBC7_18808.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18808) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18808_00 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_1RA1LC_1RG1RE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18808_01 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RE_0LE1RA_1RB1LF_0LE0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18808_02 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LE_0LE1RA_1LC1RE_1RB1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18808_03 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LE_1LC1RA_1LC1RE_1RB1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18808_04 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LE_1LC1RF_1LC1RE_1RB1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18808_05 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LB_1LE---_1RB0LF_1RA1RG_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18808_06 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RD0LE_1LF---_1RA0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18808_07 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE1RA_1RF0LB_0RC0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18808_08 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE1RA_1RF0LB_0RC0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18808_09 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE1RA_1RF0LB_0RC1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18808_10 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD1LE_0LC---_1LF0LF_1RG0RC_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18808_11 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE---_0LF0LF_1RA0LG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18808_12 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE---_1RD0LF_1RA0LG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18808_13 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE0LG_1RB0LF_1RE1LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18808_14 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RE_1RB0LF_1RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
