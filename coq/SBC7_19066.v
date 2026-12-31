(* SBC7_19066.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19066) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19066_00 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD---_1LE1LG_0LB1LC_0LG1LE_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD---_1RE1RG_0RB1RC_0RG1RE_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19066_01 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LC1LD_---0LE_1RA1RF_1LB0LG_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_1RC1RD_---0RE_1LA1LF_1RB0RG_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F G [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19066_02 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RF0LE_0RF1RA_1LA0RG_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19066_03 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD0LG_1RE0RA_0LB0LF_0RC1LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19066_04 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0RC_0RB1LE_1LA0LF_0LG---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0LC_0LB1RE_1RA0RF_0RG---_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19066_05 : ~halts (TM_from_str "1RB0RE_1RC1RA_0RD0LG_1RE1LG_1LF0RB_---0LA_1LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19066_06 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RA_1LA0LE_0LG0LF_0RG0RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19066_07 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RA_1LA0LE_0LG0LF_0RG0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19066_08 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RE_1LA0LE_0LG0LF_1LD0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19066_09 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RE_1LA0LE_0LG0LF_1LD0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19066_10 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RE_1LA0LE_1LG0LF_1LD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19066_11 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RE_1LA0LE_1LG0LF_1LD0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19066_12 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RG_1LA0LE_---1LF_0RG1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19066_13 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RG_1LG0LE_---1LF_0RG1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19066_14 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RG_1RE0LE_---1LF_0RG1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
