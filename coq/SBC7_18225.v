(* SBC7_18225.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18225) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18225_00 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RA_0LE0LG_1LB0LE_0RC1LD_1LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18225_01 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RA_0LE0LG_1LB0LE_0RC1LD_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18225_02 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1LB_1RE0LG_1LC0RA_0RE0LF_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18225_03 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1LB_1RE0LG_1LC0RA_0RE0LG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18225_04 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1LB_1RE0LG_1LC0RA_0RE1LC_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18225_05 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RF_1RE0LG_1LC0RA_0RE1LD_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18225_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RA0LE_0LD1RC_1LF1RG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18225_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0LE0LE_1LF1RC_0LG1RD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18225_08 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RA_0LE0LF_0LG1LB_0RC1LE_1LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18225_09 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1LF_1LE1RA_0LB1LB_0RG0LD_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18225_10 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1LF_1LE1RA_0LB1LB_0RG0LD_1LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_18225_11 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RG_1LE0RA_1RE0LF_1LG0RA_0LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C D [0] [1] [1;0;0] [1] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_18225_12 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RG_1LE0RD_1RE0LF_1LG0RA_0LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_18225_13 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RG_1RE1RF_0LF0RA_1LD1LG_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=1 *)
Lemma sbc7_18225_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LA0LE_1LB1LE_0RB1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.
