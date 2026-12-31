(* SBC7_19390.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19390) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19390_00 : ~halts (TM_from_str "1RB1LC_0LA0LB_0LD0LG_0RE0RE_1RF1RB_1LB1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0RD0RG_0LE0LE_1LF1LB_1RB1LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19390_01 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD1RG_1RF0RE_0RD---_1LB0RA_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19390_02 : ~halts (TM_from_str "1RB1LC_0LA0LC_0LD0LG_1RE1LF_0RF0LB_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19390_03 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LD0RD_0LE0LG_1RF1LC_0RC0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RD_1RD0LD_0RE0RG_1LF1RC_0LC0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19390_04 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LD0RD_0LE1RG_0LF1LB_1RA---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RD_1RD0LD_0RE1LG_0RF1RB_1LA---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19390_05 : ~halts (TM_from_str "1RB1LC_0LA0LD_1RC1RD_0RE1LG_1RF0RD_1RB0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19390_06 : ~halts (TM_from_str "1RB1LC_0LA0LD_1RC1RD_0RE1LG_1RF0RD_1RB0RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19390_07 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1LF0RE_0LF1LB_0RG0LC_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1RF0LE_0RF1RB_0LG0RC_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19390_08 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1LF0RE_0LF1LB_0RG1LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1RF0LE_0RF1RB_0LG1RA_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19390_09 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1LF0RE_0LF1LB_0RG1LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1RF0LE_0RF1RB_0LG1RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19390_10 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1LF0RE_0LF1LB_0RG1LF_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1RF0LE_0RF1RB_0LG1RF_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19390_11 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1RE0RD_0LF0RG_1LB1LF_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1LE0LD_0RF0LG_1RB1RF_0LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19390_12 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1RG0RE_0LF1LB_0RD1LA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1LG0LE_0RF1RB_0LD1RA_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19390_13 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD0LB_1LE0RE_0LF0LG_1RC1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD0RB_1RE0LE_0RF0RG_1LC1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19390_14 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD0LB_1RF0RE_0RD---_1RG0RF_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
