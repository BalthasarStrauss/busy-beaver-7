(* SBC7_18025.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18025) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18025_00 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0LD_0LB1LE_1RF0RA_0RG1RC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18025_01 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_0RC---_1LA0RF_0LG0LG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001010 d1a=- *)
Lemma sbc7_18025_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_0RA0RG_1LC1LB_0RC---_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A C [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18025_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1RD_1LE0RG_1LA0LE_1RD---_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18025_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RC---_1LA1RA_0LF1LG_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18025_05 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RF0RD_1RE0RB_1LA1RE_1LG1LB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18025_06 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1RD_0LA0RF_1LA1RE_1RG0RC_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18025_07 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_0LE1LB_1LA1RE_1RG0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18025_08 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA1RB_0RG0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18025_09 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA1RE_1RG0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18025_10 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1LG_1LC1RA_0LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18025_11 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1LG_1LD1RA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18025_12 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1LG_1LG1RA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18025_13 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1RG_1LC1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18025_14 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1RG_1LC1RA_0LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
