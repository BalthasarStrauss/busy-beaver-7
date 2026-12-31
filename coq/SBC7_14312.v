(* SBC7_14312.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14312) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14312_00 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RE1LD_1LB0RF_0RD1LA_0LC1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1LE1RD_1RB0LF_0LD1RA_0RC1LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14312_01 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RE1LD_1LB0RF_0RD1LA_0LC1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1LE1RD_1RB0LF_0LD1RA_0RC1LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14312_02 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RE1LD_1LB0RF_0RD1LA_0LC1RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1LE1RD_1RB0LF_0LD1RA_0RC1LE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14312_03 : ~halts (TM_from_str "1RB0LG_0LC0LF_0LA0RD_1RE0LC_1LB1RB_1LD0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_0RA0LD_1LE0RC_1RB1LB_1RD0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14312_04 : ~halts (TM_from_str "1RB0LG_0LC0LF_0LA0RD_1RE0LC_1LB1RB_1LD1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_0RA0LD_1LE0RC_1RB1LB_1RD1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14312_05 : ~halts (TM_from_str "1RB0LG_0LC0LF_0LA0RD_1RE0LC_1LB1RB_1LD1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_0RA0LD_1LE0RC_1RB1LB_1RD1LG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14312_06 : ~halts (TM_from_str "1RB0LG_0LC0LF_0LA0RD_1RE1RB_1LB1RB_1LD0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_0RA0LD_1LE1LB_1RB1LB_1RD0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14312_07 : ~halts (TM_from_str "1RB0LG_0LC0LF_0LA1RD_1RE1LG_1LB1LC_---1LC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_0RA1LD_1LE1RG_1RB1RC_---1RC_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E A E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14312_08 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RD1RC_1LC1RE_1LF0RA_1LD1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_0LD1LC_1RC1LE_1RF0LA_1RD1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14312_09 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RD1RD_0RE---_1LF1RA_0LA0RC_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14312_10 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RD1RD_0RE---_1LF1RA_0LA0RC_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14312_11 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RD1RD_0RE---_1LF1RA_0LA0RC_0LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14312_12 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RD1RD_0RE---_1LF1RA_0LA0RC_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14312_13 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RD1RD_0RE---_1LF1RA_0LA0RC_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14312_14 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RE1LD_1RE0LE_1RF1LB_1LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_0LE1RD_1LE0RE_1LF1RB_1RA0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
