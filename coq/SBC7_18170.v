(* SBC7_18170.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18170) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18170_00 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LD_1RF0LD_0LC0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18170_01 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LD_1RF0LD_0LC0RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18170_02 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB0LG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18170_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB1RA_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18170_04 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB1RA_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18170_05 : ~halts (TM_from_str "1RB---_0LC0RG_1RE0LD_1LC1LD_0RA1RF_1RG1RB_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18170_06 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1RD_1LE0LD_1RF0LD_0LC0RA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18170_07 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LB_1RE0RE_1RG1RF_0RE0RD_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18170_08 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LB_1RE0RE_1RG1RF_0RE0RD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18170_09 : ~halts (TM_from_str "1RB---_0LC1LC_1LD0LC_1RE0RG_0RB0RF_1RD1RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18170_10 : ~halts (TM_from_str "1RB---_0LC1LD_0LA0RD_1LE0RF_1RD0LB_1RE0RG_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18170_11 : ~halts (TM_from_str "1RB---_0LC1LE_0LA1LD_1LA0LC_1RF1RE_1LD0RG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18170_12 : ~halts (TM_from_str "1RB---_0LC1LE_0RD0RC_1LA0RG_1RD0LF_1LE0LD_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18170_13 : ~halts (TM_from_str "1RB---_0LC1LE_1LE0LD_1LA0RF_1RD0LC_1RG0LD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18170_14 : ~halts (TM_from_str "1RB---_0LC1LE_1RG0LD_1LA0RC_1RD0LF_1LE0LD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
