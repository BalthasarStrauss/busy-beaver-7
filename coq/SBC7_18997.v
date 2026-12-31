(* SBC7_18997.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18997) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18997_00 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LG_1RE1LE_1RF1RF_1LC0RA_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G F E [0] [1] [0] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18997_01 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LG_1RE1LG_1RF1RF_1LC0RA_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G F E [0] [1] [0] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18997_02 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LC_0LA0RC_1LE0LF_1LG1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD1RC_0RA0LC_1RE0RF_1RG1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18997_03 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LE_0RE0LA_1LF0RG_0LC0LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD1RE_0LE0RA_1RF0LG_0RC0RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18997_04 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE0LF_1RF1LC_0RC1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE0RF_1LF1RC_0LC1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18997_05 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE0LG_1RF1LC_0RC1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE0RG_1LF1RC_0LC1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18997_06 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE0RF_1RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE0LF_1LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18997_07 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE0RF_1RB1LC_0LG0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE0LF_1LB1RC_0RG0RF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18997_08 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE1RF_1RB1LC_---0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE1LF_1LB1RC_---0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18997_09 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE1RF_1RB1LC_0LE0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE1LF_1LB1RC_0RE0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18997_10 : ~halts (TM_from_str "1RB0RE_0RC0LB_0LD1RG_1RE---_1LA1LF_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18997_11 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA0RB_1LA1RA_0RD0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18997_12 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RG_0LE0RA_0RB1LF_0LC1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18997_13 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD---_1LE0RG_1LA0LF_0LA0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_18997_14 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RA_0LA0LD_0RF---_1RG1LG_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
