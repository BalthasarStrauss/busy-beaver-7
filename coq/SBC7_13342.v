(* SBC7_13342.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13342) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13342_00 : ~halts (TM_from_str "1RB0LB_1RC0LD_0LB0RG_0RE1RD_1LF0RG_0LA---_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13342_01 : ~halts (TM_from_str "1RB0LB_1RC0LD_0LB1RG_0RE1RD_1LF0RG_0LA---_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13342_02 : ~halts (TM_from_str "1RB0LB_1RC0LD_0LD0LA_1RG1LE_1LC0RF_0LD1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RD_0RD0RA_1LG1RE_1RC0LF_0RD1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13342_03 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RF_0LE0LD_0RC1RC_1RG---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13342_04 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RF_1LG1LE_1LB0LA_0LA0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB0LF_1RG1RE_1RB0RA_0RA0LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13342_05 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE1LF_0LF1RA_0RG1LD_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE1RF_0RF1LA_0LG1RD_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13342_06 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD0RG_0LE1RB_1RF0LG_1LA---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13342_07 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0LD_0LA0RB_0RF1RE_1RG---_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [0;1] [1] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13342_08 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0LE_0RG0LA_1RC0RF_1RD---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13342_09 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RE_0LG1RA_0LG1LF_0RC---_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LE_0RG1LA_0RG1RF_0LC---_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13342_10 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RF_0LA1RA_0RC1RE_1RE0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13342_11 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RF_0LA1RA_0RC1RE_1RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13342_12 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RF_0LA1RA_0RC1RE_1RE0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13342_13 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RF_0LA1RA_0RC1RE_1RE1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13342_14 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RF_0LA1RA_0RC1RE_1RE1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
