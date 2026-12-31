(* SBC7_15613.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15613) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15613_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RG_1LB0RE_0RF0LD_0LA1RC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15613_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RG_1LB0RE_0RF0LD_0LA1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15613_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RG_1LB0RE_0RF0LE_0LD1RC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15613_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RG_1LB0RE_0RF0LE_0LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15613_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RG_1LB0RE_0RF0LE_0LD1RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15613_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RG_1LB0RE_1RB0LD_0LD1RC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15613_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RG_1LB0RE_1RB0LD_0LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15613_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RG_1LB0RE_1RB0LD_0LD1RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15613_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_0LE0RB_1LB1LD_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_0RE0LB_1RB1RD_---0LG_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=01111 d1a=01 *)
Lemma sbc7_15613_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LE_0RE0LC_1RG1LA_1RA0RE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1] [0] [0;1;1;0;1] [0;1;1;1;1] [1;0;0;1;1] [0;1] [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15613_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LE_1RE---_0RC0LF_1RG1LA_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RE_1LE---_0LC0RF_1LG1RA_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15613_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LE_1RE---_1LA0LF_1RG1LA_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RE_1LE---_1RA0RF_1LG1RA_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15613_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RB_0LE0RD_1LA0LG_0RC0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LB_0RE0LD_1RA0RG_0LC0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15613_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RB_0LE0RF_1LA0LG_0RC0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LB_0RE0LF_1RA0RG_0LC0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15613_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RB_0LE1RB_1LA0LG_0RC0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LB_0RE1LB_1RA0RG_0LC0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
