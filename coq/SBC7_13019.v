(* SBC7_13019.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13019) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13019_00 : ~halts (TM_from_str "1RB---_1LB1LC_0RD1RE_0RG0LE_1LF0RD_1RG1LC_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13019_01 : ~halts (TM_from_str "1RB---_1LB1LC_0RD1RF_0RE0LD_0LF0RA_1LG0RD_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13019_02 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0LF_0RD0RE_0RB1RE_1LG0LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1RD0RF_0LD0LE_0LB1LE_1RG0RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13019_03 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LF_0LB0RE_0RB0RC_1LG0RE_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RF_0RB0LE_0LB0LC_1RG0LE_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13019_04 : ~halts (TM_from_str "1RB---_1LB1LC_1RD1LG_0RF0LE_0LC0RC_1LE1RD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD1RG_0LF0RE_0RC0LC_1RE1LD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13019_05 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0LC_1LE1RG_0LF0RC_1RC1RB_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13019_06 : ~halts (TM_from_str "1RB---_1LB1RC_0RF0LD_0LE0RE_1RC1LG_1LD1LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LF0RD_0RE0LE_1LC1RG_1RD1RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13019_07 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13019_08 : ~halts (TM_from_str "1RB---_1LB1RC_1RG1RD_0LE0LF_0RA0LF_1LD0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13019_09 : ~halts (TM_from_str "1RB---_1LC---_0LE0RD_0RF0LB_1RD1RB_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13019_10 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13019_11 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE0LG_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE0RG_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13019_12 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13019_13 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13019_14 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
