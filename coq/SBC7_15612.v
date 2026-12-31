(* SBC7_15612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_15612_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE1RE_0RF1RG_0RD1LG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD---_1RE1LE_0LF1LG_0LD1RG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A E [1] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15612_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1RE1LD_1LF0RA_0RE1RG_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15612_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1RE1LD_1RB0RA_0RE1RG_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15612_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1RE1LD_1RB0RA_0RE1RG_1LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15612_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LC_1LE0RD_0LB1LG_1RB0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RC_1RE0LD_0RB1RG_1LB0LE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15612_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LE_1LE0LG_1LF0LA_1RD1LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RE_1RE0RG_1RF0RA_1LD1RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15612_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LE_1LE1LG_1LF0LA_1RD1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RE_1RE1RG_1RF0RA_1LD1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15612_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0RF_1RE1LD_1RC0RA_0RE1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15612_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1RB_1RE1LD_1RA0RA_0RE1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15612_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD---_1LB0LE_1RF1LD_1LE0LG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0LD---_1RB0RE_1LF1RD_1RE0RG_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15612_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1LG_1LB0RE_0RF0LE_0LD1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15612_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RE_0RG0LE_1LA0RD_1RE---_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15612_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RE_0RG0LE_1LA0RD_1RE---_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15612_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RE_0RG0LE_1LA0RD_1RE---_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15612_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RG_0RE0LD_0LB0RF_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
