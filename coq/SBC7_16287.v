(* SBC7_16287.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16287) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16287_00 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD1RB_0RG0RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD1LB_0LG0LF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16287_01 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LD0RC_1RE1LA_0RB0LG_0RC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RD0LC_1LE1RA_0LB0RG_0LC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_16287_02 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LE0RD_1RG0RB_1LF---_1RC0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RE0LD_1LG0LB_1RF---_1LC0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16287_03 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LA0LD_0RE---_0LC0RG_1LB1RE_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_1RA0RD_0LE---_0RC0LG_1RB1LE_0LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16287_04 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LA0LD_0RE---_0LC0RG_1LB1RE_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_1RA0RD_0LE---_0RC0LG_1RB1LE_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16287_05 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LA0LD_0RE0RG_0LC0LB_---1RD_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_1RA0RD_0LE0LG_0RC0RB_---1LD_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16287_06 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LA0LD_0RE0RG_0LC0LB_---1RD_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_1RA0RD_0LE0LG_0RC0RB_---1LD_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16287_07 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LA1RD_---0RB_0LF1RB_1LB0LC_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RA1LD_---0LB_0RF1LB_1RB0RC_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16287_08 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LA1RD_---0RE_0LF1RB_0RB0LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RA1LD_---0LE_0RF1LB_0LB0RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16287_09 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LA1RD_---0RE_0LF1RB_0RB0LC_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RA1LD_---0LE_0RF1LB_0LB0RC_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16287_10 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LA1RD_---0RE_0LF1RB_0RB0LC_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RA1LD_---0LE_0RF1LB_0LB0RC_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16287_11 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LA1RD_---0RE_0LF1RB_0RG0LC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RA1LD_---0LE_0RF1LB_0LG0RC_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16287_12 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LA1RD_0LB0RB_0LF0RC_0RB0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RA1LD_0RB0LB_0RF0LC_0LB0RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16287_13 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LC0LD_0RE1LF_1RA0LF_1LG---_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0RC0RD_0LE1RF_1LA0RF_1RG---_1LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16287_14 : ~halts (TM_from_str "1RB1LE_1LC1LG_0RA0LD_1LE---_1RF0LF_0LC0RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_0LA0RD_1RE---_1LF0RF_0RC0LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
