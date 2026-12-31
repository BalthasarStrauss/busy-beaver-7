(* SBC7_12922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12922_00 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RG_0RE0LD_1LF1RA_0LC0RG_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12922_01 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RA_0LA1LE_0LC0RF_0RG0LC_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12922_02 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RG_0RE0LE_1LF1RA_0LC0RD_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_12922_03 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RG_0LG0LE_0RG0LF_1LE0RD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010111 d1=011011 d1a=- *)
Lemma sbc7_12922_04 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0RB_1LE0RF_0LF1RE_1LA0LG_1LC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [1] [0] [0;0;1] [0] [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12922_05 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RE_0LF0LC_1LD0RG_1LA0RC_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12922_06 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LA0LE_0LC0RE_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12922_07 : ~halts (TM_from_str "1RB---_1RC1RD_1LB1LE_0RG0RC_---0LF_0RA1LG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12922_08 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RE_1RG0LE_0RG1LF_0RD1RF_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A D [1] [0] [0;0;1] [0] [0;0;1;1;0] [1;0;1;1;0] [0;0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12922_09 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1LC_1RA1LC_0RB0RF_0LC0RG_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12922_10 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RG_0LF0LE_1LD0LE_1RF0RC_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12922_11 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RG_1LE0RB_1RD0LF_1LE1LD_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12922_12 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_1RA1LE_0LD1LE_0RB0RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_12922_13 : ~halts (TM_from_str "1RB---_1RC1RF_1LC1RD_0RG0LE_1LA0LF_0RC1RG_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12922_14 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1LD_0RB1LE_0LF0RD_1RD0LD_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
