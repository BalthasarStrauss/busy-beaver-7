(* SBC7_15531.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15531) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15531_00 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LE1RB_1LG1LF_0LA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RE1LB_1RG1RF_0RA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15531_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0RE1LG_0LF1LF_0LA0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0LE1RG_0RF1RF_0RA0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15531_02 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0LB_0LA1RB_0LG---_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0RB_0RA1LB_0RG---_1RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15531_03 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0LB_0LA1RB_0LG0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0RB_0RA1LB_0RG0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15531_04 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0LG_1LA0RD_0LB1LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0RG_1RA0LD_0RB1RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15531_05 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0RB_0LA1LB_0LE1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0LB_0RA1RB_0RE1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15531_06 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0RB_0LA1LB_0LG1LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0LB_0RA1RB_0RG1RF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_15531_07 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0RG_1LA1RB_0LD1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0LG_1RA1LB_0RD1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15531_08 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA1LA_0LA1RB_0LG0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA1RA_0RA1LB_0RG0RF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15531_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA1LF_0LA1LB_0RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA1RF_0RA1RB_0LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15531_10 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA1LF_0LA1LB_0RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA1RF_0RA1RB_0LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15531_11 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA1RB_0LA1LB_0LG1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA1LB_0RA1RB_0RG1RF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15531_12 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA1RE_0LF1LB_1RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA1LE_0RF1RB_1LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15531_13 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA1RF_0LA1LB_0LG0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA1LF_0RA1RB_0RG0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15531_14 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RF_0LE0LG_0RE1LF_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LF_0RE0RG_0LE1RF_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.
