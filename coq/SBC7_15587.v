(* SBC7_15587.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15587) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15587_00 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0LG_0RF0LD_0RD1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0RG_0LF0RD_0LD1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15587_01 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RA_0RA0LD_1RG1RC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LA_0LA0RD_1LG1LC_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15587_02 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RA_0RA0LG_0LE1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LA_0LA0RG_0RE1LC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15587_03 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RA_0RA0LG_0LE1RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LA_0LA0RG_0RE1LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15587_04 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RA_0RA0LG_1LF1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LA_0LA0RG_1RF1LE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15587_05 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RA_0RA0LG_1RA1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LA_0LA0RG_1LA1LC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15587_06 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RA_0RA1LG_0LE1RC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LA_0LA1RG_0RE1LC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15587_07 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RA_0RA1LG_1LF1RC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LA_0LA1RG_1RF1LC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15587_08 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RA_0RA1LG_1RA1RC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LA_0LA1RG_1LA1LC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15587_09 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RF_0RA---_1LB0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LF_0LA---_1RB0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15587_10 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RF_0RA---_1LB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LF_0LA---_1RB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15587_11 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0RF_0RA---_1LB0LG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0LF_0LA---_1RB0RG_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=1 *)
Lemma sbc7_15587_12 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA1LD_0RA0LG_0LE1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA1RD_0LA0RG_0RE1LC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15587_13 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA1LD_0RA0LG_1RA1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA1RD_0LA0RG_1LA1LC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15587_14 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA1RG_0RA0RA_0LC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA1LG_0LA0LA_0RC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
