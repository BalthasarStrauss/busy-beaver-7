(* SBC7_17525.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17525) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17525_00 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1RF1LE_1RF0RA_1RG0RE_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1LF1RE_1LF0LA_1LG0LE_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [0] [1] [0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_17525_01 : ~halts (TM_from_str "1RB0LC_1LA0LF_0RD1RE_1LE---_1LF0RG_0LB1LG_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RF_0LD1LE_1RE---_1RF0LG_0RB1RG_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17525_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD1LE_1RC---_1LF1RE_0LG1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LD1RE_1LC---_1RF1LE_0RG1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17525_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LF_1LD1RE_1RB1RE_1LA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RF_1RD1LE_1LB1LE_1RA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17525_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0RD_0RE1LG_1RC0LF_0LD0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD0LD_0LE1RG_1LC0RF_0RD0RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G C [1] [1] [0;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_17525_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LB_1LE0RG_1RF1LB_1LF1RC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RB_1RE0LG_1LF1RB_1RF1LC_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [1] [1] [1;0;1;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17525_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0LF_1RB0RA_0LA---_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA0RF_1LB0LA_0RA---_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17525_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0LF_1RB0RA_0LA---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA0RF_1LB0LA_0RA---_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17525_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0LF_1RB0RE_0LA---_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA0RF_1LB0LE_0RA---_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17525_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0LF_1RB0RE_0LA---_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA0RF_1LB0LE_0RA---_0LG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17525_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LF_1RB0RA_1RC---_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA1RF_1LB0LA_1LC---_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17525_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RB0RA_0LG---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_1LB0LA_0RG---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17525_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RF0RA_0LA1LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_1LF0LA_0RA1RG_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17525_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LG_0LF0RA_0RA0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RG_0RF0LA_0LA0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17525_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LD_1LA0LF_0RF0RA_0LA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RD_1RA0RF_0LF0LA_0RA0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F F C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
