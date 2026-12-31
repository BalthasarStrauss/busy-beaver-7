(* SBC7_19843.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19843) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19843_00 : ~halts (TM_from_str "1RB1LF_0LC0LB_0LA1RD_0RE---_1LC0RC_1LG0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RB_0RA1LD_0LE---_1RC0LC_1RG0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19843_01 : ~halts (TM_from_str "1RB1LF_0LC0LB_0LA1RD_0RE0LB_1LD0RF_1LG0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RB_0RA1LD_0LE0RB_1RD0LF_1RG0LC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19843_02 : ~halts (TM_from_str "1RB1LF_0LC0LB_0LA1RD_0RE1RB_0RF1LG_1LB0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RB_0RA1LD_0LE1LB_0LF1RG_1RB0LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19843_03 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE0LB_1LC0RC_1LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE0RB_1RC0LC_1RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19843_04 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE1LG_1LC0RC_0LD0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE1RG_1RC0LC_0RD0LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19843_05 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE1LG_1LC0RC_0LD0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE1RG_1RC0LC_0RD0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19843_06 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE1LG_1LC0RC_0LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE1RG_1RC0LC_0RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19843_07 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE1LG_1LC0RC_0LD1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE1RG_1RC0LC_0RD1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19843_08 : ~halts (TM_from_str "1RB1LF_0LC0LC_0LA1RD_0RE1LG_1LC0RC_0LD1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RC_0RA1LD_0LE1RG_1RC0LC_0RD1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19843_09 : ~halts (TM_from_str "1RB1LF_0LC0LD_1LE0RD_0LE1LB_0RF1LA_1RC0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RD_1RE0LD_0RE1RB_0LF1RA_1LC0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_19843_10 : ~halts (TM_from_str "1RB1LF_0LC0LE_0RG0RD_0RE0RC_0LF1LB_1LA---_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RE_0LG0LD_0LE0LC_0RF1RB_1RA---_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F A [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19843_11 : ~halts (TM_from_str "1RB1LF_0LC0LF_0LA1RD_0RE0LC_1LC1RB_0LD0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RF_0RA1LD_0LE0RC_1RC1LB_0RD0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19843_12 : ~halts (TM_from_str "1RB1LF_0LC0LF_1LD0RD_1RE1LD_1LA0RD_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RF_1RD0LD_1LE1RD_1RA0LD_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19843_13 : ~halts (TM_from_str "1RB1LF_0LC0LF_1LD0RD_1RE1LD_1LA0RD_1LB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RF_1RD0LD_1LE1RD_1RA0LD_1RB1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19843_14 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA0RD_1RE1LB_1LA0RA_1RD---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA0LD_1LE1RB_1RA0LA_1LD---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
