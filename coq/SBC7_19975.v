(* SBC7_19975.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19975) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19975_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1RC1LA_0RF1RE_1LE1RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1LC1RA_0LF1LE_1RE1LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19975_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1RC1LA_0RF1RE_1RB0LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1LC1RA_0LF1LE_1LB0RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19975_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1RC1LA_0RF1RE_1RB1RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1LC1RA_0LF1LE_1LB1LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19975_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA0LD_1LA0RA_1RF0LB_0RB1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19975_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1LD_1LA1LE_0RC0LF_0RA---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1RD_1RA1RE_0LC0RF_0LA---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19975_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1LD_1LA1LE_0RC0LF_0RA---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1RD_1RA1RE_0LC0RF_0LA---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19975_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_---0LE_0LA1RF_0RB0LC_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_---0RE_0RA1LF_0LB0RC_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19975_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_0RB0LE_0LA1RF_0RB---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_0LB0RE_0RA1LF_0LB---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19975_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_0RB0LE_0LA1RF_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_0LB0RE_0RA1LF_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19975_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE0LD_0LB---_0RF0LC_1LA1RF_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE0RD_0RB---_0LF0RC_1RA1LF_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19975_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA0RE_1RC0LF_0RA---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA0LE_1LC0RF_0LA---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19975_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA0RE_1RC0LF_0RA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA0LE_1LC0RF_0LA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19975_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA0RE_1RC0LF_0RA---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA0LE_1LC0RF_0LA---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19975_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0LC---_0RF1LF_0LG1LC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0RC---_0LF1RF_0RG1RC_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19975_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB---_1RF1RB_0LE1LB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB---_1LF1LB_0RE1RB_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.
