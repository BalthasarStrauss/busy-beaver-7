(* SBC7_20045.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20045) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20045_00 : ~halts (TM_from_str "1RB1RB_1LC0RD_0RA0LD_1RE1LF_1RB0RG_0RF0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20045_01 : ~halts (TM_from_str "1RB1RB_1LC0RD_0RA0LD_1RE1LF_1RB0RG_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20045_02 : ~halts (TM_from_str "1RB1RB_1LC0RD_1RA0LD_0LC1LE_1LF1LG_1LB0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LD_1LA0RD_0RC1RE_1RF1RG_1RB0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20045_03 : ~halts (TM_from_str "1RB1RB_1LC0RD_1RA0LD_0LC1LE_1LF1LG_1LD0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LD_1LA0RD_0RC1RE_1RF1RG_1RD0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20045_04 : ~halts (TM_from_str "1RB1RB_1LC0RD_1RD0LB_0LA1RE_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_20045_05 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RA0LD_1LB0LF_0RF1RA_0RG0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_0LA0RD_1RB0RF_0LF1LA_0LG0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_20045_06 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RA0LD_1LB0LF_0RF1RA_1RG0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_0LA0RD_1RB0RF_0LF1LA_1LG0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_20045_07 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RD0LC_1LE1RF_1LB0RD_1RA1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20045_08 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LA0LD_0RB0LF_1LF0RC_0LG0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1RA0RD_0LB0RF_1RF0LC_0RG0LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20045_09 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LA0LD_0RB0LF_1LF0RC_0LG1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1RA0RD_0LB0RF_1RF0LC_0RG1LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20045_10 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LE0LD_0LC0LG_0RF0LA_1RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1RE0RD_0RC0RG_0LF0RA_1LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20045_11 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LE0LD_0LC0LG_0RF0LA_1RB1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1RE0RD_0RC0RG_0LF0RA_1LB1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20045_12 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LE0LD_0LC1LG_0RF0LA_1RB1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1RE0RD_0RC1RG_0LF0RA_1LB1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20045_13 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LE0LD_0LC1LG_0RF0LA_1RB1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1RE0RD_0RC1RG_0LF0RA_1LB1RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_20045_14 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LF0LD_1RE0LB_1RA0RD_0LA0LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.
