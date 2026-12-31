(* SBC7_19531.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19531) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19531_00 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_0LE1LG_1LA0LG_1RC0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LA_0RE1RG_1RA0RG_1LC0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19531_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_0RE0LA_1LA0RG_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19531_02 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_1LE---_1RC1RG_0RC1LE_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19531_03 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LE1RD_0RB0LA_1RD1LF_1LG0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RE1LD_0LB0RA_1LD1RF_1RG0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19531_04 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19531_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19531_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE0LD_1LE1LE_1LA0LG_1RB0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0LE0RD_1RE1RE_1RA0RG_1LB0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19531_07 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RF0LD_0LE1RG_1RC0LA_1RD1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G F [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19531_08 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LE0LD_0RC1LA_1RC1LB_0RG---_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RE0RD_0LC1RA_1LC1RB_0LG---_1LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19531_09 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LE1LD_1RE---_0LF0LA_1RG0RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RE1RD_1LE---_0RF0RA_1LG0LA_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_19531_10 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LE1LD_1RE---_0LF0LA_1RG0RA_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RE1RD_1LE---_0RF0RA_1LG0LA_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19531_11 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG0LD_1RE1LA_1RA1RC_0RE---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG0RD_1LE1RA_1LA1LC_0LE---_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19531_12 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG0LD_1RE1LA_1RA1RC_0RE---_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG0RD_1LE1RA_1LA1LC_0LE---_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19531_13 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RB0LD_1LE1LB_1LC1LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LB0RD_1RE1RB_1RC1RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19531_14 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0LA0RE_1RB1LG_1RE0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
