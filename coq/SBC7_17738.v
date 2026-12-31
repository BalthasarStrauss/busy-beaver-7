(* SBC7_17738.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17738) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17738_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA0RF_1RB0LE_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA0LF_1LB0RE_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17738_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA0RF_1RB0LE_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA0LF_1LB0RE_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17738_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA0LG_1RB0LE_0LC0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA0RG_1LB0RE_0RC0LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17738_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA0LG_1RB0LE_0LC1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA0RG_1LB0RE_0RC1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17738_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA1LE_1RB0LG_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA1RE_1LB0RG_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17738_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA1LE_1RB1LG_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA1RE_1LB1RG_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17738_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC---_0RF1LF_0LG0LG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC---_0LF1RF_0RG0RG_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17738_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0LG_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0RG_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17738_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0LG_0RF0LA_1LE1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0RG_0LF0RA_1RE1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17738_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0RD_0RF---_1LE0RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0LD_0LF---_1RE0LG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17738_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0RD_0RF---_1LE1RG_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0LD_0LF---_1RE1LG_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17738_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_0LB0RD_1LF0RC_0LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0LD_0RB0LD_1RF0LC_0RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17738_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_0LB1LC_1LF0RC_0LC0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0LD_0RB1RC_1RF0LC_0RC0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17738_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_0LB1LC_1LF0RC_0LC0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0LD_0RB1RC_1RF0LC_0RC0LG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17738_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LC_0LE0LG_1RA1RA_---1RC_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RC_0RE0RG_1LA1LA_---1LC_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C A [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.
