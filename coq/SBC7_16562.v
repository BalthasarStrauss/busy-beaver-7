(* SBC7_16562.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16562) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_00 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RC0LD_1RE1LF_0RF0LC_0LA0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0LC0RD_1LE1RF_0LF0RC_0RA0LB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16562_01 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RF0LD_1RA1LF_0LD0RE_0LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0LF0RD_1LA1RF_0RD0LE_0RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_02 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RG0LD_1RA0LA_1RB0RF_---1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_03 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RG0LD_1RE0LA_1RB0RF_---1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16562_04 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LA0LD_1LB0RG_0RF1RE_1RC0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_05 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD0RD_1RF1LE_0LC0RE_---0RA_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_1RD0LD_1LF1RE_0RC0LE_---0LA_0RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16562_06 : ~halts (TM_from_str "1RB1LG_1LC1LE_1RB0LD_1LB1LG_0LC1RF_0LF0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_1LB0RD_1RB1RG_0RC1LF_0RF0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_07 : ~halts (TM_from_str "1RB1LG_1LC1LE_1RB0LD_1RA1LF_0LD0RE_0LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_1LB0RD_1LA1RF_0RD0LE_0RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_08 : ~halts (TM_from_str "1RB1LG_1LC1LE_1RB0LD_1RC1LF_0LD0RE_0LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_1LB0RD_1LC1RF_0RD0LE_0RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_09 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_10 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_11 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_12 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_13 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16562_14 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
