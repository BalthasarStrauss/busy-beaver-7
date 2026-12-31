(* SBC7_16342.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16342) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_16342_00 : ~halts (TM_from_str "1RB1LF_0LC0LB_0LA1RD_0RE1RB_0RF0LD_1LG0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RB_0RA1LD_0LE1LB_0LF0RD_1RG0LC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16342_01 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE0LB_1LC0RC_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE0RB_1RC0LC_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16342_02 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LD1LC_1RE1RG_0RA---_1RD0RD_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16342_03 : ~halts (TM_from_str "1RB1LF_0LC0LD_1LA0RC_0LA1RE_0RF0LB_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RD_1RA0LC_0RA1LE_0LF0RB_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16342_04 : ~halts (TM_from_str "1RB1LF_0LC0LD_1LE1RD_0RC0LE_0LA0RA_1RG1RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RD_1RE1LD_0LC0RE_0RA0LA_1LG1LF_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16342_05 : ~halts (TM_from_str "1RB1LF_0LC0LE_0LA0LD_1RE1LG_0RF0LB_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_0RA0RD_1LE1RG_0LF0RB_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16342_06 : ~halts (TM_from_str "1RB1LF_0LC0LE_0LA1RD_0RE0RB_1LC0RC_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_0RA1LD_0LE0LB_1RC0LC_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16342_07 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16342_08 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC1LF_0LA0RG_1LB0LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC1RF_0RA0LG_1RB0RC_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16342_09 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC1LG_0LA---_0LD0RA_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC1RG_0RA---_0RD0LA_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16342_10 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC1LG_0LA---_0LD1LE_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC1RG_0RA---_0RD1RE_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16342_11 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC1LG_0LA0RF_1LB0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC1RG_0RA0LF_1RB0LD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16342_12 : ~halts (TM_from_str "1RB1LF_0LC0LE_1LE1RD_0RC1LG_0LA0RF_1LB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_1RE1LD_0LC1RG_0RA0LF_1RB0LD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16342_13 : ~halts (TM_from_str "1RB1LF_0LC0LF_0LA1RD_0RE---_1LC1RA_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16342_14 : ~halts (TM_from_str "1RB1LF_0LC0LF_0LE0RD_1LC0LD_1RA1RD_---0RG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
