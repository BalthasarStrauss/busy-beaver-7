(* SBC7_18216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18216_00 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1RD_0LF1LE_0RG0LD_1RC1LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18216_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE0LE_0RB1RB_0RG1RA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18216_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1RD_1RE0LE_0RB1LC_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18216_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RC1LC_1RA1LB_1RG0LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18216_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RD1LC_1RA1LB_1RG0LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18216_05 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RD1LC_1RA1LF_1RG1RC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18216_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LB1LC_1LF0RF_0RG0LD_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18216_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC1RG_1LF1LC_0RG0RC_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18216_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC1RG_1LF1RE_0RG0RC_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18216_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD0LG_0RC1RA_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18216_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_0RE0RG_1RA0LB_1RD0LD_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18216_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LF0RD_0RB0LE_0RB1RA_1RG0LD_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18216_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LF0RD_0RB1RE_0RB1RA_1RD0LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18216_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LF0RD_1RB0LE_0RB1RA_1RG0LD_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_18216_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LG0LD_1RE1LC_0RB0RA_0RE0LD_1LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [0;1] [1] [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
