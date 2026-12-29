(* SBC7_3657.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3657) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_3657_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RF_1RA0LA_0LD1RC_1RG---_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3657_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD---_0RE0RG_1LD0LF_1LA0LC_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3657_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD---_0RE0RG_1LD0LF_1LA0LG_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3657_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD---_0RE0RG_1LD0LF_1LA0RE_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3657_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD---_0RE0RG_1LD0LF_1LA1LA_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3657_05 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD---_1LA0LE_1LF1LF_0RG1RF_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001111 d1a=- *)
Lemma sbc7_3657_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD---_1LA0RG_0LD0LF_1RB1LG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100111 d1a=1 *)
Lemma sbc7_3657_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD---_1LA0RG_0LD0LF_1RB1LG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3657_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LC_1LA0RG_0LF0LF_1LA0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3657_09 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LC_1LA0RG_0LF0LF_1LA0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3657_10 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LE_1LA0RG_0LF0LF_1LA0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3657_11 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LE_1LA0RG_0LF0LF_1LA0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3657_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LE_1LC0RG_0LF0LF_1LA0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_3657_13 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RA_0LE0RG_1LF1LC_0LF1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3657_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RD_1LA1RG_1LA0LF_0RB1RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
