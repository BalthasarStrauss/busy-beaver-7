(* SBC7_15624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15624_00 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_1RE0LF_1LB0RF_0LA0RG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_1LE0RF_1RB0LF_0RA0LG_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15624_01 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_1RE0LF_1LB0RF_0LA0RG_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_1LE0RF_1RB0LF_0RA0LG_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15624_02 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_1RE0LF_1RG1RD_0LA0RD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_1LE0RF_1LG1LD_0RA0LD_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15624_03 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD0RF_1RE0LF_0LE1RA_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD0LF_1LE0RF_0RE1LA_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15624_04 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD1LG_1RE0LF_1RB1RD_0LA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD1RG_1LE0RF_1LB1LD_0RA0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15624_05 : ~halts (TM_from_str "1RB1LC_1LB1LC_0LD0LE_1RE0LG_1LF0LA_0RB1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RC_0RD0RE_1LE0RG_1RF0RA_0LB1LF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15624_06 : ~halts (TM_from_str "1RB1LC_1LB1LC_1LD0LF_0RE0LG_0RB1RE_1LE0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RC_1RD0RF_0LE0RG_0LB1LE_1RE0RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15624_07 : ~halts (TM_from_str "1RB1LC_1LB1LC_1LD0LF_1RE0LG_0RB1RE_1LE0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RC_1RD0RF_1LE0RG_0LB1LE_1RE0RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15624_08 : ~halts (TM_from_str "1RB1LC_1LB1LC_1LD0LF_1RE1LG_0RB1RE_1LE0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RC_1RD0RF_1LE1RG_0LB1LE_1RE0RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15624_09 : ~halts (TM_from_str "1RB1LC_1LB1LC_1LD0LG_1LE0RF_0RD---_0RB1RF_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RC_1RD0RG_1RE0LF_0LD---_0LB1LF_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15624_10 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE0RE_0LA1LF_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE0LE_0RA1RF_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15624_11 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE0RE_0LA1LG_0RD0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE0LE_0RA1RG_0LD0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15624_12 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE0RG_0LA---_0RD0LE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE0LG_0RA---_0LD0RE_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15624_13 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LF0RD_1LE1RG_0LA---_0RD0LE_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_0RF0LD_1RE1LG_0RA---_0LD0RE_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15624_14 : ~halts (TM_from_str "1RB1LC_1LB1RC_1LE0RD_1LE0RE_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_1RE0LD_1RE0LE_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
