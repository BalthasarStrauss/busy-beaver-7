(* SBC7_17477.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17477) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17477_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0RD_0LC1LE_1LB0LG_0RA1LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA0LD_0RC1RE_1RB0RG_0LA1RA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_17477_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB0RD_0LF1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB0LD_0RF1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17477_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD0LD_1LE1LB_1LA0LG_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD0RD_1RE1RB_1RA0RG_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_17477_03 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LA1LD_0LE1RF_1RF1LB_0RA---_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RA1RD_0RE1LF_1LF1RB_0LA---_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17477_04 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LD1RC_0RA1LE_1LF0LF_1LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RD1LC_0LA1RE_1RF0RF_1RB1RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17477_05 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LE0RD_0RA0RB_0LD1LF_0LC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1RE0LD_0LA0LB_0RD1RF_0RC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;1;1] [0] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17477_06 : ~halts (TM_from_str "1RB0LD_1LC1RE_---1LD_1LA1LF_0LF1RE_1LG0RA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_---1RD_1RA1RF_0RF1LE_1RG0LA_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17477_07 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RB1LD_1LE1LG_0LB0LD_0LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_0LB1RD_1RE1RG_0RB0RD_0RG1LF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_17477_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_1LE1LG_0LF0LF_1RE0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_1RE1RG_0RF0RF_1LE0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [0;1;1] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17477_09 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RB0RD_0LA0LE_1LF---_1RG0LB_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_0LB0LD_0RA0RE_1RF---_1LG0RB_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17477_10 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RD_0LA1LE_0LF1LG_1RE0LG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LD_0RA1RE_0RF1RG_1LE0RG_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17477_11 : ~halts (TM_from_str "1RB0LD_1RC---_1LC1RD_0LF1LE_1RC0LF_0RA1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RC1LD_0RF1RE_1LC0RF_0LA1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17477_12 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RG_1LE1LB_0LC1RF_0LA1LF_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LG_1RE1RB_0RC1LF_0RA1RF_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17477_13 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RF_0LF0LE_1RA1LC_0LE0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LF_0RF0RE_1LA1RC_0RE0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17477_14 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA0RD_0LA1LE_1LF1LG_1LC0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA0LD_0RA1RE_1RF1RG_1RC0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.
