(* SBC7_17606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17606_00 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD1LA_1LD1LB_1LC1LF_1LG0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_1LD1RA_1RD1RB_1RC1RF_1RG0LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_17606_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LG1RB_1LE1RD_1LF0RC_---1LG_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0RG1LB_1RE1LD_1RF0LC_---1RG_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17606_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0RC0LF_0LC0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0LC0RF_0RC0LG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17606_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0RC0LF_1RG0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0LC0RF_1LG0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17606_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_1RA0LF_0LC0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_1LA0RF_0RC0LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17606_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RG_1RA0LF_0LC0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LG_1LA0RF_0RC0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C F [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17606_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RG_1RG0LF_0LC0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LG_1LG0RF_0RC0LD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17606_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RA_1LF0LG_1LA1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LA_1RF0RG_1RA1LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_17606_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RA1LA_0LC0LF_---0LG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LA1RA_0RC0RF_---0RG_0LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17606_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA---_0LC1LF_1LG0LB_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA---_0RC1RF_1RG0RB_0LG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17606_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RA_0LC0LF_0LG---_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LA_0RC0RF_0RG---_0LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17606_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RG_0LC0LF_0RD---_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LG_0RC0RF_0LD---_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17606_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RC_0RG---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LC_0LG---_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17606_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1LG_0LC0LF_1RC---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RG_0RC0RF_1LC---_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17606_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RF_0LC0RC_1LD0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LF_0RC0LC_1RD0LG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
