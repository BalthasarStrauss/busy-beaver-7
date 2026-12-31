(* SBC7_14355.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14355) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LA_1LE---_1LF1LE_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0RA_1RE---_1RF1RE_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_01 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LA_1LE---_1LG1LA_1RB1LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0RA_1RE---_1RG1RA_1LB1RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_02 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1LG0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_03 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1RB0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1RB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_05 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_0LE1RA_1LC1RE_0LG0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_06 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_1LC1RA_1LC1RD_0LG0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_07 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_1LC1RA_1LC1RE_0LG0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LF_1LD1LE_1LF---_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0RF_1RD1RE_1RF---_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_09 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LF_1LE---_1LF1LE_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0RF_1RE---_1RF1RE_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_10 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LF_1LE---_1LG1LA_1RB1LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0RF_1RE---_1RG1RA_1LB1RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14355_11 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LG_1LE---_1LG1LA_1RB1LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0RG_1RE---_1RG1RA_1LB1RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_14355_12 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1LD_1LE---_1LA1LB_1RD1RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD1RD_1RE---_1RA1RB_1LD1LA_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14355_13 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD---_0RE0RA_0LF1LC_1LA0LD_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD---_0LE0LA_0RF1RC_1RA0RD_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14355_14 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD---_0RE0RA_0LF1LC_1LA0LF_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD---_0LE0LA_0RF1RC_1RA0RF_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
