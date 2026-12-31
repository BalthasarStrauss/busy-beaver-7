(* SBC7_18175.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18175) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_18175_00 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_1LA0LF_1LG0LA_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_18175_01 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_1LA0LF_1LG0LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18175_02 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LE_1RE0RD_1LF0RG_1LA0LG_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18175_03 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LE_1RE0RD_1LF0RC_1LA0LG_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18175_04 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LE_1RE0RD_1LF0RG_1LA0LG_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18175_05 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LG_1RE0RD_1LF0RC_1LA0LC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18175_06 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LG_1RE0RD_1LF0RC_1LA0LC_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18175_07 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LG_1RE0RD_1LF0RC_1LA0LC_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18175_08 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LG_1RE0RD_1LF0RC_1LA0LC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_18175_09 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RC_1LE0RB_0RF0LF_1LG0LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18175_10 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RF_1LE1RD_0LG0RF_0RA0LD_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18175_11 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_0LE1LA_1RB1LD_0RG0LE_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_18175_12 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RF_1RE0LF_1LD0RF_1RA0LG_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_18175_13 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RG_1RE0LG_1LF0LC_1RC0LG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_18175_14 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RG_0RE1LF_1LF0LD_0LG0RF_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.
