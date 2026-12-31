(* SBC7_19510.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19510) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19510_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LB_1LE0RE_0RF0LC_1RB1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RB_1RE0LE_0LF0RC_1LB1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19510_01 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LB_1LE0RE_0RF0LC_1RB1LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RB_1RE0LE_0LF0RC_1LB1RF_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19510_02 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1RE_0LE0RA_0RF0LD_0LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1LE_0RE0LA_0LF0RD_0RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19510_03 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1RE_0LE0RA_0RF0LD_0LB1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1LE_0RE0LA_0LF0RD_0RB1LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19510_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1RE_1RC0LF_0LA0RA_0LA1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1LE_1LC0RF_0RA0LA_0RA1RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19510_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0LG_0LA1RE_1LA0RF_0RD1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB0RG_0RA1LE_1RA0LF_0LD1LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19510_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0LG_0LA1RE_1LA0RF_0RD1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB0RG_0RA1LE_1RA0LF_0LD1LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19510_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LD1LG_1LE0RE_1RD0LF_1RA---_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RD1RG_1RE0LE_1LD0RF_1LA---_1LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19510_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RD1RE_0LG0RC_1LF0RA_1LB0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0LD1LE_0RG0LC_1RF0LA_1RB0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19510_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_0RA0LG_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_0LA0RG_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19510_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_1LB0LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_1RB0RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19510_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_1LB0LG_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_1RB0RG_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19510_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_1LB0LG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_1RB0RG_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19510_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_1LB0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_1RB0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19510_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_1LB0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_1RB0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
