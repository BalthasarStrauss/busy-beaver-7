(* SBC7_14346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14346_00 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD---_1LE0RE_0LF1LC_1LA1RB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD---_1RE0LE_0RF1RC_1RA1LB_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_14346_01 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0LA_0RE1LB_1LD1LE_1LB0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD0RA_0LE1RB_1RD1RE_1RB0RA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14346_02 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0LA_0RE1LB_1LE1RD_1LB0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD0RA_0LE1RB_1RE1LD_1RB0RA_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14346_03 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0LA_0RE1LB_1LE1RD_1LB0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD0RA_0LE1RB_1RE1LD_1RB0RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14346_04 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0RB_1LD1LE_0LA1LC_1RB---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD0LB_1RD1RE_0RA1RC_1LB---_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14346_05 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0RB_1LD1LE_0LA1LE_0RE---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD0LB_1RD1RE_0RA1RE_0LE---_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14346_06 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0RB_1LD1LE_0LA1LE_0RE---_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD0LB_1RD1RE_0RA1RE_0LE---_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14346_07 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LB1RD_1LE0RA_1LC1RF_---1LG_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RB1LD_1RE0LA_1RC1LF_---1RG_0RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14346_08 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LB1RD_1RE0RA_0LE1LF_1LC1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RB1LD_1LE0LA_0RE1RF_1RC1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_14346_09 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LB1RD_1RE0RA_1LE1LF_1LC1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RB1LD_1LE0LA_1RE1RF_1RC1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14346_10 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LC1LD_0LE1LF_1LA0RA_1RG1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RC1RD_0RE1RF_1RA0LA_1LG1LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14346_11 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD0RD_0LE1LG_0RF1LC_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD0LD_0RE1RG_0LF1RC_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14346_12 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD0RD_0LE1RB_0RF1LC_0LA1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD0LD_0RE1LB_0LF1RC_0RA1LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14346_13 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD0RD_0LE1RB_1RB1LC_0LA1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD0LD_0RE1LB_1LB1RC_0RA1LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14346_14 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD0RD_0LE1RB_1RB1LF_1LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD0LD_0RE1LB_1LB1RF_1RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
