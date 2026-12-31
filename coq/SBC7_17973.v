(* SBC7_17973.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17973) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17973_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RF1LD_1LE1LG_0LB0LD_1RB1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LF1RD_1RE1RG_0RB0RD_1LB1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17973_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RF1LD_1LE1LG_0LB0LD_1RB1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LF1RD_1RE1RG_0RB0RD_1LB1RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17973_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE0RA_0RB1LC_---0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE0LA_0LB1RC_---0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17973_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1LD_0LC---_1RB0LG_0RA0RF_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RE1RD_0RC---_1LB0RG_0LA0LF_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17973_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB1LD_1LE1LG_0LB0LD_1RB1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB1RD_1RE1RG_0RB0RD_1LB1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17973_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB1LD_1LE1LG_0LB0LD_1RB1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB1RD_1RE1RG_0RB0RD_1LB1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17973_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB1LD_1LE1LG_0LB0LD_1RB1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB1RD_1RE1RG_0RB0RD_1LB1RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_17973_07 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LC0RA_1LE1RF_0RF0LG_---1LA_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RC0LA_1RE1LF_0LF0RG_---1RA_1RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B G D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17973_08 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1RA_0RB0LE_0LF---_1RD1LB_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1LA_0LB0RE_0RF---_1LD1RB_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17973_09 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1RA_0RB0LE_0LF---_1RD1LB_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1LA_0LB0RE_0RF---_1LD1RB_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17973_10 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE1LF_0LB0LD_---0RA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE1RF_0RB0RD_---0LA_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17973_11 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE1LF_0LB0LD_---0RA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE1RF_0RB0RD_---0LA_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17973_12 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RD1RD_0LB1RE_0RF0LA_1LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0LD1LD_0RB1LE_0LF0RA_1RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17973_13 : ~halts (TM_from_str "1RB0LD_1LC1LG_1LD0RC_1RE1LF_1RC1LA_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_1RD0LC_1LE1RF_1LC1RA_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17973_14 : ~halts (TM_from_str "1RB0LD_1LC1LG_1LD0RD_1LF1RE_0RC0LB_1RA0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_1RD0LD_1RF1LE_0LC0RB_1LA0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
