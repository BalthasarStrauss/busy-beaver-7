(* SBC7_18108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18108_00 : ~halts (TM_from_str "1RB---_0LC1RG_1RA0RD_1LE0LG_1RF0RB_0RC1LF_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18108_01 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RF_1LE1RA_1RC0LD_1RG1LE_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18108_02 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_0LE---_0RG0LF_1RE0LB_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18108_03 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RD_0LE1RG_1RA0LF_0RG1LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18108_04 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RG_0LE0RF_1RG1LF_0LD0RG_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18108_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0RG_1RB0LF_1RE1RC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18108_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_0LC1RA_1LC1RE_0RG1RF_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18108_07 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LB_0RE0RA_0LF0LD_1LG1LB_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18108_08 : ~halts (TM_from_str "1RB---_0RC0RC_0LD0LG_0RE0RA_1RF0RC_1LC1RD_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18108_09 : ~halts (TM_from_str "1RB---_0RC0RC_0LD0LG_0RE0RA_1RF0RC_1LC1RD_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_18108_10 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LE_1RE1RA_1LF0RA_0LG1LB_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18108_11 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LE_1RE1RA_1LF1RA_0LG1LB_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18108_12 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LE_1RE1LG_1LF1RA_0LC0RD_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18108_13 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LE_1RE1LG_1LF1RA_0LC1LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18108_14 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
