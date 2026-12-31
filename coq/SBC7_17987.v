(* SBC7_17987.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17987) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17987_00 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LB_1LE0RA_0RF0LD_0RC1RG_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17987_01 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LF_1LE0RA_0RF0LD_0RC1RG_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17987_02 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RE_1LE1RG_0LG1LF_0RF0LD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17987_03 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_17987_04 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0RA_1LE0LF_0LF0LD_1RG1RD_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [0] [0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;1;0;1;0;1] [1;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17987_05 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1RC0LE_1LD1RE_1RB0RG_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17987_06 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1RC0LE_1LD1RE_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17987_07 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LC1RA_1LC1RE_0LG0RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17987_08 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1LG0RG_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17987_09 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE1RA_1LF0RF_0RD0LG_1LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17987_10 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_0RE1RA_0LF1RB_1RG0RE_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17987_11 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE0LE_0RF0LG_1LC1LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17987_12 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RA_1LE0LB_1RC0LF_0RC1RD_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17987_13 : ~halts (TM_from_str "1RB---_0RC1LC_0LD0RB_1RE0LG_0RF1LA_1LA1RG_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17987_14 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RF_1LE0LA_0LF0LF_1RG0LB_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
