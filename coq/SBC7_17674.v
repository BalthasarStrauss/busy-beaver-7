(* SBC7_17674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17674_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_0RA1RB_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_0LA1LB_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17674_01 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_0RA1RB_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_0LA1LB_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17674_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_0RG1RB_0LD1LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_0LG1LB_0RD1RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17674_03 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LB_1LA1LD_0RA0LE_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RB_1RA1RD_0LA0RE_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17674_04 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LD_1LA1LD_0RA0LE_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RD_1RA1RD_0LA0RE_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17674_05 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_1LA1LD_0RC1RB_0LD0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LA_1RA1RD_0LC1LB_0RD0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17674_06 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RB_0LG0LE_1LA1LB_0LD1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LB_0RG0RE_1RA1RB_0RD1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17674_07 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RE_1LA1LD_0RA1RB_0LD0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LE_1RA1RD_0LA1LB_0RD0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17674_08 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RC_0LF1LE_0RA0LD_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LC_0RF1RE_0LA0RD_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17674_09 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RC_1LF1LE_0RA0LD_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LC_1RF1RE_0LA0RD_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17674_10 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0LG_0LF1LE_0LC0LD_0RA---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0RG_0RF1RE_0RC0RD_0LA---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17674_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LC1LD_1RG1LE_0RA1LA_0LB---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RC1RD_1LG1RE_0LA1RA_0RB---_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_17674_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_0RA1LE_1LA1LC_0LE0LE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_0LA1RE_1RA1RC_0RE0RE_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_17674_13 : ~halts (TM_from_str "1RB0LF_1RC1LA_0LD0RB_1LB0RE_1RD1LF_0RF1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0RD0LB_1RB0LE_1LD1RF_0LF1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B D [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17674_14 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD---_1LE0RE_0LB0RG_0LG0LE_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD---_1RE0LE_0RB0LG_0RG0RE_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
