(* SBC7_15558.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15558) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15558_00 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LD1LF_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RD1RF_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15558_01 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF---_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF---_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15558_02 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF0RC_0LA1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF0LC_0RA1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15558_03 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF0RF_0LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF0LF_0RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15558_04 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF0RG_0LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF0LG_0RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15558_05 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE0LG_1LF1LB_0LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE0RG_1RF1RB_0RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15558_06 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_0RE1LG_1LF0LF_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_0LE1RG_1RF0RF_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15558_07 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_1RE0LF_1LE0LA_0LA0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_1LE0RF_1RE0RA_0RA0LG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15558_08 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_1RE0LG_1LE0LA_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_1LE0RG_1RE0RA_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15558_09 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD1RB_1RE0LG_1LE0LA_0RC0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD1LB_1LE0RG_1RE0RA_0LC0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_15558_10 : ~halts (TM_from_str "1RB1LC_0RC1LF_0RD0RG_1RE0LE_1LA---_1RC1LB_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C G [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15558_11 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LA_1RD1RE_1LC0RB_1RF1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15558_12 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0LD_0RA---_0LA0RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0RD_0LA---_0RA0LG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15558_13 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0LD_0RA0LG_0LE1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0RD_0LA0RG_0RE1LF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15558_14 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0LD_0RA0LG_0LE1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0RD_0LA0RG_0RE1LF_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
