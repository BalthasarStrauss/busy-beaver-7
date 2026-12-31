(* SBC7_17954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17954_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE0LE_0LA1LB_1RB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE0RE_0RA1RB_1LB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17954_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE0LE_0LA1LB_1RB0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE0RE_0RA1RB_1LB0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17954_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RE_0RE0LF_---1LA_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1LE_0LE0RF_---1RA_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17954_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD---_1LD1LE_0LB0LG_1RB1LA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD---_1RD1RE_0RB0RG_1LB1RA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17954_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD---_1LD1LE_0LB0LG_1RB1LF_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD---_1RD1RE_0RB0RG_1LB1RF_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17954_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LE_0LE0RG_0RF1RA_1RC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17954_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_1LE0RF_1LF1LD_0LB0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_1RE0LF_1RF1RD_0RB0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17954_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_1LE0RF_1LF1LD_0LB0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_1RE0LF_1RF1RD_0RB0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17954_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_1LE1LF_1LF0LD_0LB0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_1RE1RF_1RF0RD_0RB0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17954_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_1LE1LF_1LF0LD_0LB0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_1RE1RF_1RF0RD_0RB0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17954_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0RF_1LE---_1LF1LC_0LB0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD0LF_1RE---_1RF1RC_0RB0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17954_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0RF_1LE---_1LF1LC_0LB0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD0LF_1RE---_1RF1RC_0RB0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17954_12 : ~halts (TM_from_str "1RB0LC_1LA1LC_0LD0RF_0RE0LG_1LB0RC_1RE1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RC_0RD0LF_0LE0RG_1RB0LC_1LE1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17954_13 : ~halts (TM_from_str "1RB0LC_1LA1LC_0LD0RF_0RE1LG_1LB0RC_1RE1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RC_0RD0LF_0LE1RG_1RB0LC_1LE1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17954_14 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LF_0RF1RE_1RB0RE_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RF_0LF1LE_1LB0LE_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
