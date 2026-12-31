(* SBC7_18509.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18509) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18509_00 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1LD_1LB1RG_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18509_01 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1LD_1LB1RG_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18509_02 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1LD_1LB1RG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18509_03 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1LG_1LB1RC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18509_04 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1LG_1LG1RC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18509_05 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1RD_1LA0RD_0LD1LB_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18509_06 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1RD_1LA0RG_0LD1LB_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18509_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1RD_1RE0LG_1LF0RA_0RE1LC_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18509_08 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LC1RD_1LA---_1LA1LB_1RG1RA_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18509_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LC1RD_1LA---_1LA1LB_1RG1RA_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18509_10 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RB1RD_1LA0LE_1LD---_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18509_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1LA---_0RB1LB_1RG1RA_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18509_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1LA---_0RB1LB_1RG1RA_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_18509_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1LA---_0RE1LB_1RG1RA_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_18509_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1LA---_0RE1LB_1RG1RA_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
