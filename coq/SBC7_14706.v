(* SBC7_14706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_00 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD0LC_1RE1RG_0LB0LF_1RB---_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_01 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD0LF_1RE1RG_0LB0LA_1LB0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_02 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD0LG_1LE1RF_0LB1RF_0RA1LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14706_03 : ~halts (TM_from_str "1RB0RC_1RC1LE_1RD0RC_1LB1RF_0LD0LF_0RE0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_04 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0LG_0LB1RE_0RF---_1LG0RD_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RF_0RD0RG_0RB1LE_0LF---_1RG0LD_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_05 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD---_1LE1RG_0LB0LE_0LB1RE_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_06 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD---_1RE1RG_0LB0LG_0LB0LC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_07 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD0LA_1RE1RG_0LB---_0RF1LE_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_08 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD0LC_1RE1RG_0LB---_0LB0LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_09 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_10 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD0LG_1LE0RE_0LB0RG_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RF_0LD0RG_1RE0LE_0RB0LG_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_11 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD0LG_1LE0RE_0LB1LC_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RF_0LD0RG_1RE0LE_0RB1RC_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14706_12 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD0LG_1LE1LB_0LB---_1LA1LD_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RF_0LD0RG_1RE1RB_0RB---_1RA1RD_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14706_13 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD1LF_1LE1RC_0LB---_0LG0LA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RF_0LD1RF_1RE1LC_0RB---_0RG0RA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14706_14 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD1RE_1LE1RC_0LB---_0LG0LA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RF_0LD1LE_1RE1LC_0RB---_0RG0RA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
