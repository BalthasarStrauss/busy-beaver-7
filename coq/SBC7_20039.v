(* SBC7_20039.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20039) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20039_00 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0LC_1LE0LF_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20039_01 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0LC_1LE1LF_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20039_02 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0LD_1LE0LF_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20039_03 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0RD_1LE---_1LF0LC_1RG1LE_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_20039_04 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0RE_1RE1RF_0RF0LF_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_20039_05 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0RE_1RE1RF_0RF0LF_1LC1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20039_06 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD1RG_1LE---_0LE1LF_0LA0LB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20039_07 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_0LE1RF_1LC1RE_1RB---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20039_08 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC1RF_1LC1RD_1RB---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20039_09 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC1RF_1LC1RE_1RB---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20039_10 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1RE1RA_1LC0RF_0LD---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20039_11 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_0RE1RA_0LF---_1LC1RF_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20039_12 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_0RE1RG_0LF---_1LC1RF_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20039_13 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_0RE1RG_1LB---_1LC1RF_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20039_14 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_0LC---_1LC1RF_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
