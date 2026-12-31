(* SBC7_15421.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15421) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_00 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LD1LF_0LA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RD1RF_0RA0LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_01 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LD1LF_0LA1LB_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RD1RF_0RA1RB_0LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_02 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF---_0LA1RB_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF---_0RA1LB_0LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_03 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF0RF_0LA1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF0LF_0RA1RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_04 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF0RF_0LA1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF0LF_0RA1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_05 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1LF_0LA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1RF_0RA0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_06 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1LG_0LA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1RG_0RA0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_07 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1RB_0LA0RA_0RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1LB_0RA0LA_0LG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_08 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1RD_0LA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1LD_0RA0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_09 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE1LD_1LF0LF_0LA1RB_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE1RD_1RF0RF_0RA1LB_0LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_10 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF0LG_0LA1RE_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF0RG_0RA1LE_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_11 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF0RF_0LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF0LF_0RA0LG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_12 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF0RF_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF0LF_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_13 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF0RF_0LA1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF0LF_0RA1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15421_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF0RG_0LA0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF0LG_0RA0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
