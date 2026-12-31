(* SBC7_18850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18850_00 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1RA0LE_0RG1RF_0RD---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18850_01 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RF_1RD0LE_1LF0LE_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18850_02 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RF_1RE0LE_1LF0LE_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18850_03 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1LB_1RD0LE_1LF0LE_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18850_04 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1LB_1RE0LE_1LF0LE_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18850_05 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RA_1LB1RE_0RF1LE_0RA0LC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18850_06 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RE_1RA1RC_0LF---_0RG1LF_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18850_07 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0LE_0LC---_1LF1RE_1RA0LE_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18850_08 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0LE_0LC1RF_1LC1RE_0LA---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18850_09 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LC_0LC0RE_0RF1LD_---1LA_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18850_10 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LC_0LC0RE_1RF1LD_---1RG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18850_11 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LC_0LC0RE_1RF1LD_---1RG_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18850_12 : ~halts (TM_from_str "1RB0RB_0LB0RC_1LD1RE_0LE---_0RF0LG_1LA1RF_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18850_13 : ~halts (TM_from_str "1RB0RB_0LB1RC_0RD0RA_1RE0LD_0LF---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18850_14 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD0RA_0RE0LF_1LB---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
