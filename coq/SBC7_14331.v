(* SBC7_14331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14331_00 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LE1LD_1LA1LF_1RA0RB_---0LC_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RE1RD_1RA1RF_1LA0LB_---0RC_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14331_01 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RE1LD_1LB1LE_0RF0LA_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1LE1RD_1RB1RE_0LF0RA_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14331_02 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RE1LD_1LB1LF_0RD0LA_0RG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1LE1RD_1RB1RF_0LD0RA_0LG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14331_03 : ~halts (TM_from_str "1RB0LG_0LC1RF_0LE0RD_1LC---_1RA0LA_0RG1RC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14331_04 : ~halts (TM_from_str "1RB0LG_0LC1RF_0RF0LD_1LE0RB_1LF1LD_1RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_0LF0RD_1RE0LB_1RF1RD_1LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=- *)
Lemma sbc7_14331_05 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LC1LD_0LE0LA_1LA0RA_0RC1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RC1RD_0RE0RA_1RA0LA_0LC1LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14331_06 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD0RC_0LE0RB_1LA---_0RA0LF_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14331_07 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD0RD_0RE0LG_1LB1RA_0RE---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14331_08 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD0RD_0RE0LG_1LB1RA_0RE---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14331_09 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1RC_0RA0LE_1LA---_0LG1LA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD1LC_0LA0RE_1RA---_0RG1RA_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14331_10 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1RC_0RA0LE_1LA---_0LG1LA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD1LC_0LA0RE_1RA---_0RG1RA_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14331_11 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1RC_0RC0LE_1LA---_0LG1LA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD1LC_0LC0RE_1RA---_0RG1RA_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14331_12 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1RC_1RF0LE_1LA---_0LG1LA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD1LC_1LF0RE_1RA---_0RG1RA_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14331_13 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LB0RB_0RB1RB_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RE1RD_1RB0LB_0LB1LB_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14331_14 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LB0RB_1RC1RB_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RE1RD_1RB0LB_1LC1LB_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
