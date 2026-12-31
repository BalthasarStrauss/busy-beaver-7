(* SBC7_15815.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15815) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15815_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_1LC0LA_1LG0RD_---0LG_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_1RC0RA_1RG0LD_---0RG_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15815_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_1LC0LA_1LG0RD_---0RG_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_1RC0RA_1RG0LD_---0LG_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15815_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_1LC0LA_1LG1RF_---0LG_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_1RC0RA_1RG1LF_---0RG_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15815_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_1RF0LA_0LF0RD_0RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_1LF0RA_0RF0LD_0LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15815_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LE0LA_0LF1LG_0RC0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RE0RA_0RF1RG_0LC0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15815_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RE_0LC1LE_0RB0RG_1RC1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15815_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0LC0LE_0RD---_0LG1LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15815_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0LC0LE_0RD---_1RC1LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15815_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0LC1LE_0RB---_1RC1LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15815_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_0LE1LD_1LA0LC_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LG_0RE1RD_1RA0RC_1LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15815_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LC1LA_0LE0LG_1LA0LB_0RF1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RC1RA_0RE0RG_1RA0RB_0LF1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15815_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LC1LA_0LE0LG_1LA1LE_0RF1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RC1RA_0RE0RG_1RA1RE_0LF1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15815_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LC_1LE1RB_1RG0LA_1RE1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15815_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LC_1LE1RB_1RG0LA_1RE1RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15815_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0LD_0RF1RE_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
