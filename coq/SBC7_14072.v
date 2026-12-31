(* SBC7_14072.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14072) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14072_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_1LA0RF_0LA1RF_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14072_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_1LA0RF_0LA1RF_1LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14072_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_1RE0RF_0LA1RF_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14072_03 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_1RE0RF_0LA1RF_1LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14072_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_1LA0RF_0LA1RD_1LA0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14072_05 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_1LA0RF_0LA1RD_1LA0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14072_06 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_1LA0RF_0LA1RD_1LA0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14072_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_0RD1LD_1LE1RB_1LC1LF_1LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_0LD1RD_1RE1LB_1RC1RF_1RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14072_08 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB1RE_---1LE_0LF1LB_0RA1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB1LE_---1RE_0RF1RB_0LA1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14072_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB1RG_0RA1LE_0LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB1LG_0LA1RE_0RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14072_10 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LG_0LF0RE_1RC0RC_0LA---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_14072_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LG_0RA1LA_0LF0LC_1RE1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0RG_0LA1RA_0RF0RC_1LE1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_14072_12 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LG_0RA1LA_0LF0LC_1RG1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0RG_0LA1RA_0RF0RC_1LG1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14072_13 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_0RC0LA_1LF---_1RG0LF_1LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14072_14 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RG_0LG1RE_1LA1RF_0LD---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
