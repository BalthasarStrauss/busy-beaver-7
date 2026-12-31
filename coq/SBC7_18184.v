(* SBC7_18184.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18184) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18184_00 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RE_0LE0RA_1RF0LB_0RC1RB_0LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18184_01 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_0LE0RA_0LF0LF_1RA0LB_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18184_02 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_0LE0RA_1RD0LF_1RA0LB_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18184_03 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_0LE0RA_1RG0LF_1RA0LB_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_18184_04 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1RC_1LE0RB_0RF0LF_1LG0LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_18184_05 : ~halts (TM_from_str "1RB---_0RC1RA_0RD0RF_1LE0LD_0LF0RB_0LG1LC_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18184_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_0LE1LA_1RC0LF_0LB0RC_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18184_07 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0LE_1RE1RA_1LF0RC_0RD0LG_1LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18184_08 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RF_1RE1RA_1LC0RC_0LG1LF_0LE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18184_09 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LE_0RE0RA_1LF0RC_0LG0LE_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18184_10 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LE_0RE0RA_1LF0RC_0LG1LB_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18184_11 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LE_1RE0RA_1LF0RC_1RD0LG_1LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18184_12 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1LG_1RE0RD_1LF0RC_1LA0LC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18184_13 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE1RG_1RB0LF_0RC0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_18184_14 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LE_1LC0RA_0LF1LF_1LG0LD_1RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
