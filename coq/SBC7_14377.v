(* SBC7_14377.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14377) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14377_00 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RG0LD_1RA1LF_---0RD_0LA0LB_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_0LG0RD_1LA1RF_---0LD_0RA0RB_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14377_01 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RA0LD_1LA---_1RD1RF_0RB0LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LA0RD_1RA---_1LD1LF_0LB0RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14377_02 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RA0LD_1RA0LA_0RG0RF_1RC---_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14377_03 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RA0LD_1RA1LF_---0RC_0LA1LB_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LA0RD_1LA1RF_---0LC_0RA1RB_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14377_04 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RB0LD_1LB0LG_0LC1RF_0RA---_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LB0RD_1RB0RG_0RC1LF_0LA---_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14377_05 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RB0LD_1RA1LF_---0RD_0LA1LB_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LB0RD_1LA1RF_---0LD_0RA1RB_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14377_06 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RB1LD_1LE0LC_1LF1RA_1RE0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LB1RD_1RE0RC_1RF1LA_1LE0RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14377_07 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RB1LD_1LE0LC_1LF1RA_1RE1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LB1RD_1RE0RC_1RF1LA_1LE1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14377_08 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RD0LD_1RA0LF_0RA0RC_1RB0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14377_09 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RE0LD_0RB1LF_0RD0RF_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LE0RD_0LB1RF_0LD0LF_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14377_10 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RE0LD_1RA1LF_---0RD_0LA0LB_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LE0RD_1LA1RF_---0LD_0RA0RB_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14377_11 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RE1LD_1RE1LB_0RG0LF_---0LD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LE1RD_1LE1RB_0LG0RF_---0RD_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14377_12 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RE1LD_1RE1LB_0RG0LF_---0LD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LE1RD_1LE1RB_0LG0RF_---0RD_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14377_13 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RF0LD_1LA---_---1RC_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LF0RD_1RA---_---1LC_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14377_14 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RF0LD_1LA---_1RB1RC_0LG1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LF0RD_1RA---_1LB1LC_0RG1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
