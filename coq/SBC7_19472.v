(* SBC7_19472.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19472) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19472_00 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LE_0LA0LF_0RA0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RE_0RA0RF_0LA0LG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19472_01 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LE_0LA0LF_0RA1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RE_0RA0RF_0LA1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19472_02 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LE_0LA0LF_0RG0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RE_0RA0RF_0LG0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19472_03 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LF_0LA0RF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RF_0RA0LF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19472_04 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LF_0LA0RF_0LA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RF_0RA0LF_0RA1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19472_05 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LG_0LA0LF_0RA0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RG_0RA0RF_0LA0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19472_06 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LG_0LA0LF_0RA0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RG_0RA0RF_0LA0RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19472_07 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LG_0LA0LF_0RA0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RG_0RA0RF_0LA0RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19472_08 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0RE_0LA0LF_0RA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0LE_0RA0RF_0LA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19472_09 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LB_0LA0LF_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RB_0RA0RF_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19472_10 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LB_0LA0LF_0RA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RB_0RA0RF_0LA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19472_11 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LE_0LA0LF_0RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RE_0RA0RF_0LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19472_12 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LE_0LA0LF_0RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RE_0RA0RF_0LA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19472_13 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LE_0LA0LF_0RA0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RE_0RA0RF_0LA0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19472_14 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LG_0LA0LF_0RA0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RG_0RA0RF_0LA0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
