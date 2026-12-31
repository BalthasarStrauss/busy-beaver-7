(* SBC7_19043.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19043) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19043_00 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LA_0LB1RC_0LE1RF_0RD0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19043_01 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RA1LD_1LB0LC_0LG0LF_1RC---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LA1RD_1RB0RC_0RG0RF_1LC---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19043_02 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RA1LD_1LB0RG_0LG0LF_1RC---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LA1RD_1RB0LG_0RG0RF_1LC---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19043_03 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RA1LD_1LB1RB_0LG0LF_1RC---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LA1RD_1RB1LB_0RG0RF_1LC---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19043_04 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RB0LD_1RA1LF_0LD0RA_0LG---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LB0RD_1LA1RF_0RD0LA_0RG---_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19043_05 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LA1LD_1LB0LG_0LF0LF_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RA1RD_1RB0RG_0RF0RF_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19043_06 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD0LC_1LA0LG_0LC1RF_0LA0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD0RC_1RA0RG_0RC1LF_0RA0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0;1] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19043_07 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD1LC_1RA0LF_0RD1RA_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD1RC_1LA0RF_0LD1LA_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19043_08 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LE1LD_1LB0LG_0LF0LF_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RE1RD_1RB0RG_0RF0RF_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19043_09 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LF1LD_1RB1LC_---1RA_0RC0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RF1RD_1LB1RC_---1LA_0LC0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19043_10 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LF1LD_1RB1LC_---1RA_1RB0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RF1RD_1LB1RC_---1LA_1LB0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19043_11 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE0LD_1LC0RE_0LA1RF_0RG0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19043_12 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE0LD_1LC0RE_0LA1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19043_13 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE0LD_1LC0RE_0LA1RF_1RG0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19043_14 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE0LD_1LC1RB_0LA1RF_0RG0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
