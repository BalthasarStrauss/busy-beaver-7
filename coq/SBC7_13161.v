(* SBC7_13161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13161_00 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1RE0LE_0RB0LA_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13161_01 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LA_0RB0LE_0RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=00 d1=01 d1a=11 *)
Lemma sbc7_13161_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LE1LD_0LC0RG_1LA0RE_1RB0RD_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RE1RD_0RC0LG_1RA0LE_1LB0LD_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [0] [1] [0] [0;0] [0;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13161_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RA0LD_0LE1RD_1RC1LF_0RG0LD_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13161_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1LC_1RA0LE_0RA0LC_0RA0RG_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13161_05 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LC1RB_1RA0LF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13161_06 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0RE1RG_0LB0RA_0LG1LC_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13161_07 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0RE1RG_0LB0RA_0LG1RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13161_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1RE1LF_0RB0LB_0LD0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13161_09 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB1LE_1RF1LC_0RB0LF_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13161_10 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB1RC_1RF0LF_0RB0LA_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_13161_11 : ~halts (TM_from_str "1RB---_1LC1RG_0LE1LD_1LB0LB_1LF0RB_1LA0RE_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13161_12 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB1RE_0LF0LA_1RD0LD_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13161_13 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB1RE_0LF0LE_1RD0LD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13161_14 : ~halts (TM_from_str "1RB---_1LC1RG_0RG0LD_0LE0RC_1RF0LF_0RA1RB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
