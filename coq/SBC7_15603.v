(* SBC7_15603.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15603) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15603_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG1RF_1LD---_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15603_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG1RF_1LD---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15603_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG1RF_1LD---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15603_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG1RF_1LD---_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15603_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG1RF_1LD---_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15603_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0RF_1RG0LB_1RC1LG_1RA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15603_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD1RF_0RG0LB_1RF---_1LA0RD_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15603_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD1RF_0RG0LB_1RF---_1LA0RD_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15603_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD1RF_0RG0LB_1RF---_1LA0RD_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15603_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LA_0RG0LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RA_0LG0RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15603_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LA_0RG0LG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RA_0LG0RG_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15603_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LA_0RG1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RA_0LG1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15603_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LA_1LG0LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RA_1RG0RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15603_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LA_1LG0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RA_1RG0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15603_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LA_1LG0LG_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RA_1RG0RG_0LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
