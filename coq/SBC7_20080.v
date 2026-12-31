(* SBC7_20080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20080_00 : ~halts (TM_from_str "1RB1RC_0LC---_1RG0LD_0RE0LD_1LF1LB_1LD0RA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20080_01 : ~halts (TM_from_str "1RB1RC_0LC---_1RG0RD_0LE1RG_1LF1RE_1RA0LE_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20080_02 : ~halts (TM_from_str "1RB1RC_0LC---_1RG1RD_0LE0LG_1RA0LF_1LE1RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20080_03 : ~halts (TM_from_str "1RB1RC_0LC---_1RG1RD_0LE0LG_1RA0LF_1LE1RF_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20080_04 : ~halts (TM_from_str "1RB1RC_0LC---_1RG1RD_0LE0RG_1RA0LF_1LE1LF_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20080_05 : ~halts (TM_from_str "1RB1RC_0LC0LA_1LD1RD_1RE0LC_0LF0LB_1RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20080_06 : ~halts (TM_from_str "1RB1RC_0LC0LC_0RG1LD_0LE0LB_1RF0LF_0RA---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20080_07 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_1LB0RG_1RF0RA_1RD1LF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20080_08 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_1LB1RB_0RF0RG_1LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20080_09 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_1LB1RG_1RF0RA_1RD1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20080_10 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB0LE_0LF---_0RG1RF_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20080_11 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB1LC_0RF0LE_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20080_12 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_1LB1RB_0RF0RG_1LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_20080_13 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RF1LD_0RE0LB_1RA0LE_0RG---_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_20080_14 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RF1LD_0RE0LB_1RA0LE_0RG---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
