(* SBC7_15092.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15092) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15092_00 : ~halts (TM_from_str "1RB0RG_0LC---_0LE1LD_1LC0RA_1RE1RF_0RA1RC_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15092_01 : ~halts (TM_from_str "1RB0RG_0LC---_0LE1RD_0LE0RF_1RF1LE_1RA1LC_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15092_02 : ~halts (TM_from_str "1RB0RG_0LC---_0RD0LB_0RE1LF_1LC0RA_1LG0LG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0LD0RB_0LE1RF_1RC0LA_1RG0RG_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B A [0] [0] [0;0;1] [0] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15092_03 : ~halts (TM_from_str "1RB0RG_0LC---_0RD0LB_0RE1LF_1LF0RA_1LG0LG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0LD0RB_0LE1RF_1RF0LA_1RG0RG_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B A [0] [0] [0;0;1] [0] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15092_04 : ~halts (TM_from_str "1RB0RG_0LC---_0RD1LC_1LF1RE_1RF1LA_0LA1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15092_05 : ~halts (TM_from_str "1RB0RG_0LC---_0RD1LC_1RA0LE_0LF0LC_1RG1RF_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15092_06 : ~halts (TM_from_str "1RB0RG_0LC---_0RF0LD_0RE1LF_1LD1RC_1LG0RD_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15092_07 : ~halts (TM_from_str "1RB0RG_0LC---_1LA0LD_0LE0RE_1RF1LG_1RC1RB_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RA0RD_0RE0LE_1LF1RG_1LC1LB_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_15092_08 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1LC_1RE0LA_0RF0RF_1RA1RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15092_09 : ~halts (TM_from_str "1RB0RG_0LC---_1LE0LD_1RE0LE_0RF1RA_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15092_10 : ~halts (TM_from_str "1RB0RG_0LC---_1LE0RD_1RC1LD_0RC1LF_1LG1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RE0LD_1LC1RD_0LC1RF_1RG1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15092_11 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1RD_1RE0LG_0RC0RB_0LD0RA_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15092_12 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1RD_1RE0LG_0RC0RB_0LD0RA_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15092_13 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1RD_1RE0RB_0RC0LA_0LD0RG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15092_14 : ~halts (TM_from_str "1RB0RG_0LC---_1RD0LC_1LD1RE_1RD0RF_1LG1RA_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
