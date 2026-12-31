(* SBC7_17122.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17122) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17122_00 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1RD_0RE0RB_0RF0RD_1LC1RA_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17122_01 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_0LE0LF_1RC0LC_0RG0RC_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17122_02 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_0LE0LF_1RC0LC_0RG0RC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17122_03 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_0LE0LF_1RC0LC_0RG0RC_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17122_04 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_1LE0RA_0LF0LC_1RG0LC_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17122_05 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LC_1LE1RG_0LF0RC_1RC1RB_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_17122_06 : ~halts (TM_from_str "1RB1RF_0LC---_0RD1LC_1RA0RE_0RF0LG_1LD1RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D F [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17122_07 : ~halts (TM_from_str "1RB1RF_0LC---_0RD1LD_1LE0LB_1RA0RC_0RG0RA_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17122_08 : ~halts (TM_from_str "1RB1RF_0LC---_0RD1LD_1LE0LB_1RA1LE_0RG0RA_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17122_09 : ~halts (TM_from_str "1RB1RF_0LC---_0RE0RD_1LE0RA_1RA0LF_0LE1RG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17122_10 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA0RC_0RG0RA_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17122_11 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA0RC_0RG0RA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17122_12 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA0RC_0RG0RA_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17122_13 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA0RC_0RG0RA_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17122_14 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LG_1RA0RC_0RG0RA_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
