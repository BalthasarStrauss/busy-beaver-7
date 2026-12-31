(* SBC7_16800.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16800) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16800_00 : ~halts (TM_from_str "1RB1RD_0LB1RC_0LA---_1RE0LG_0LF0RA_0RD1RG_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16800_01 : ~halts (TM_from_str "1RB1RD_0LB1RC_0RD0LD_1LE1RF_0LA0RC_0RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16800_02 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LA---_0LF0RE_1LD0RA_0LG0LD_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16800_03 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LD1RA_0LF0RE_---0RC_1LG0LC_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16800_04 : ~halts (TM_from_str "1RB1RD_0LC---_0LF0LD_0RE0RG_1LC1RF_1RG0LG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16800_05 : ~halts (TM_from_str "1RB1RD_0LC---_0LF0RD_0RE0RA_1LC1RF_1RG0LG_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16800_06 : ~halts (TM_from_str "1RB1RD_0LC---_0RF0LD_0RE1RB_1LB1RC_1LG0RD_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16800_07 : ~halts (TM_from_str "1RB1RD_0LC---_1LD0RB_1LE1RF_1RA0RG_0RE1LF_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16800_08 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1LD_1LE1RF_1RA0RG_0RE1LF_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16800_09 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1RD_1LE1RG_1RA0RF_0RD0LC_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16800_10 : ~halts (TM_from_str "1RB1RD_0LC---_1LE0RD_1RC1RG_1RA0LF_1LE1RC_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16800_11 : ~halts (TM_from_str "1RB1RD_0LC---_1LE0RD_1RC1RG_1RA0LF_1LE1RF_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16800_12 : ~halts (TM_from_str "1RB1RD_0LC---_1LE0RD_1RC1RG_1RA1RF_0RG1LF_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16800_13 : ~halts (TM_from_str "1RB1RD_0LC---_1LF0RD_1RE1RG_1LF1RC_1RA0LE_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16800_14 : ~halts (TM_from_str "1RB1RD_0LC---_1LF1RD_0RE0RA_1RC0RG_1LE0LG_0LG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
