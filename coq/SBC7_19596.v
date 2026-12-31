(* SBC7_19596.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19596) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA0LF_1LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA0RF_1RG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA0LG_0RF1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA0RG_0LF1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_02 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA0LG_0RF1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA0RG_0LF1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA0LG_0RF1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA0RG_0LF1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA0LG_0RF1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA0RG_0LF1LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA1LG_0RF1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA1RG_0LF1LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA1LG_0RG---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA1RG_0LG---_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_0LF1LG_0RC0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_0RF1RG_0LC0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LA0LF_0RC0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RA0RF_0LC0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LA0LF_0RE0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RA0RF_0LE0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19596_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LA1LF_1RB0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RA1RF_1LB0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19596_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LC_0LE0LG_1LA---_1RA1RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RC_0RE0RG_1RA---_1LA1LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19596_12 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LC_0LE0LG_1RA---_1RA1RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RC_0RE0RG_1LA---_1LA1LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19596_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LC_1LE0LG_1LA---_1RA1RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RC_1RE0RG_1RA---_1LA1LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_19596_14 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0LD_1LC---_0LF0LA_1RE0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0RD_1RC---_0RF0RA_1LE0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
