(* SBC7_14099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14099_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LG_1LA---_1RA1LF_0LC0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_14099_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LA0LC_1LG0LF_---1LE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LA_1RA0RC_1RG0RF_---1RE_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14099_02 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LA0RF_0LA1RD_1LB0RE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14099_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LA0RF_0LA1RD_1LB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14099_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_0LE1LB_0LA0RF_1LD0RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14099_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_0LE1RF_0LA0RF_1LD0RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14099_06 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_1LA1RF_0LA1RD_0RC0LD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14099_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_1LA1RF_0LA1RD_0RC0LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14099_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_1LA1RF_0LA1RD_0RC0LG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14099_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_1LA1RF_0LA1RD_0RC0RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14099_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_1LA1RF_0LA1RD_1LD0RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14099_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_1LA1RF_0LA1RD_1LD0RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14099_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_1LA1RF_0LA1RD_1LG0RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_14099_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RC_1LA0RB_0RF1LE_0LB0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_14099_14 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RC_1LA0RB_1RG1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.
