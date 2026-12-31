(* SBC7_13362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13362_00 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RG_0LE0RF_1RF1LD_0RC1RB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13362_01 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RG_0LE0RF_1RF1LD_0RC1RB_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13362_02 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RG_0LE0RF_1RF1RC_0RC0LC_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13362_03 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RG_1RE0LE_0RC1LF_0LD0RE_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13362_04 : ~halts (TM_from_str "1RB0LC_0LA---_1RA1LD_1LE0LC_1RF0RC_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13362_05 : ~halts (TM_from_str "1RB0LC_0LA---_1RA1LD_1LE0LC_1RF0RC_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13362_06 : ~halts (TM_from_str "1RB0LC_0LA---_1RA1RD_0LD1LE_0LF1RG_1RE1LF_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13362_07 : ~halts (TM_from_str "1RB0LC_0LA---_1RA1RD_0RE0LD_1LF1RG_1LC0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13362_08 : ~halts (TM_from_str "1RB0LC_0LA---_1RA1RD_0RE0LD_1LF1RG_1LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13362_09 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LC_1RE1RF_0LF1LG_0RG1LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13362_10 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LD_0RE1RA_1LF1RG_0LC0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13362_11 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13362_12 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LE_0RE0LB_0RF1RG_1RG0RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13362_13 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LE_0RE0LB_0RF1RG_1RG1RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_13362_14 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LE_0RE0RG_1LF1RA_0RD0RF_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1;1] 15000%N. Qed.
