(* SBC7_14237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14237_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LF0RD_0RB0RE_1RC1RA_1LE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RF0LD_0LB0LE_1LC1LA_1RE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=00011 d1=01011 d1a=01 *)
Lemma sbc7_14237_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE---_1LA1LB_0LC1RG_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE---_1RA1RB_0RC1LG_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [1] [1] [0;1;0] [1] [0;0;0;1;1] [0;1;0;1;1] [0;1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14237_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE---_1RB1LC_0LC1LG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE---_1LB1RC_0RC1RG_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14237_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RA_1LF0LG_0LC0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LA_1RF0RG_0RC0RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E A [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14237_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LA_0RD1LC_0LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RA_0LD1RC_0RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14237_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LG_0RF1LC_0LC1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RG_0LF1RC_0RC1RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14237_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LG_1LA1LC_0LC1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RG_1RA1RC_0RC1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14237_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0RD_---1RE_1LE1LF_1LG0LC_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0LD_---1LE_1RE1RF_1RG0RC_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14237_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RC1LD_1LE1RA_1RE1RD_0RD0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14237_09 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RD0RD_1RG0LE_1LA---_0LD0RG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LD0LD_1LG0RE_1RA---_0RD0LG_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14237_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RD1RC_1LD1LE_---0LF_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LD1LC_1RD1RE_---0RF_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14237_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RE0LD_0RB0LA_1RF0LE_0RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14237_12 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RE0LD_1RC1LE_0LA0RF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LE0RD_1LC1RE_0RA0LF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14237_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RE1LD_1LE---_1LA0RA_1LE0RG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LE1RD_1RE---_1RA0LA_1RE0LG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14237_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RE1LD_1LE---_1LA0RA_1LE0RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LE1RD_1RE---_1RA0LA_1RE0LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
