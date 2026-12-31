(* SBC7_14232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14232_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LE0LD_0RB---_1RB1LA_1LE1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RE0RD_0LB---_1LB1RA_1RE1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14232_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LE1LD_1LA---_1RB1LA_1LA1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RE1RD_1RA---_1LB1RA_1RA1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14232_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LE1LD_1LA---_1RB1LE_1LA1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RE1RD_1RA---_1LB1RE_1RA1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14232_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LE1LD_1LE---_1RB1LA_1LE1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RE1RD_1RE---_1LB1RA_1RE1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14232_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG0LD_1LA1LE_1RB1RE_0LC1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG0RD_1RA1RE_1LB1LE_0RC1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14232_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1LA0LB_1RB1LA_1LD0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG1RD_1RA0RB_1LB1RA_1RD0RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14232_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1LA0LB_1RB1LA_1LD0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG1RD_1RA0RB_1LB1RA_1RD0RE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14232_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_0RE0LA_1LF0RD_0LC0LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_0LE0RA_1RF0LD_0RC0RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14232_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LA1LG_1RB0RF_0LC1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_1RA1RG_1LB0LF_0RC1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14232_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LA1LG_1RB1LA_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_1RA1RG_1LB1RA_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14232_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LB0LF_0RA1RA_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LB0RD_1RB0RF_0LA1LA_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14232_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LB0LF_0RA1RC_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LB0RD_1RB0RF_0LA1LC_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14232_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB1LD_1LA---_1RB1LA_1LA1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LB1RD_1RA---_1LB1RA_1RA1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14232_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB1LD_1LA---_1RB1LC_1LA1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LB1RD_1RA---_1LB1RC_1RA1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14232_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB1LD_1LA---_1RB1LE_1LA1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LB1RD_1RA---_1LB1RE_1RA1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
