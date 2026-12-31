(* SBC7_19479.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19479) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19479_00 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RD_0LA1RE_0LB0LF_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LD_0RA1LE_0RB0RF_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19479_01 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RD_0LA1RE_0LB0LF_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LD_0RA1LE_0RB0RF_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19479_02 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RE_0LA0RF_0LA1LF_0RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LE_0RA0LF_0RA1RF_0LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19479_03 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RE_0LA0RG_0LA1LF_0RB---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LE_0RA0LG_0RA1RF_0LB---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19479_04 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RE_0LA1LE_0LA1RF_0LB1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LE_0RA1RE_0RA1LF_0RB1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19479_05 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD1RE_0LA0RG_0RC1LF_0LD0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD1LE_0RA0LG_0LC1RF_0RD0LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19479_06 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0LF_1LE1LB_0LA0LE_0LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0RF_1RE1RB_0RA0RE_0RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19479_07 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0LF_1LE1RB_0LA0LE_0LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0RF_1RE1LB_0RA0RE_0RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19479_08 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0LG_1LE1LB_---0LF_0LA0LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0RG_1RE1RB_---0RF_0RA0RE_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19479_09 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0LG_1LE1LB_---0LF_0LA0LE_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0RG_1RE1RB_---0RF_0RA0RE_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19479_10 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0LG_1LE1RB_---0LF_0LA0LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0RG_1RE1LB_---0RF_0RA0RE_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19479_11 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD1LG_1LE1RB_---0LF_0LA0LE_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD1RG_1RE1LB_---0RF_0RA0RE_1LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19479_12 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA1RB_0RF0LG_---0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA1LB_0LF0RG_---0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19479_13 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA1RB_0RF0LG_0LA0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA1LB_0LF0RG_0RA0LD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19479_14 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA1RB_0RF0LG_0LD0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA1LB_0LF0RG_0RD0LD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
