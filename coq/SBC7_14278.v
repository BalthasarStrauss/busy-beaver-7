(* SBC7_14278.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14278) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14278_00 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_0RA1LE_0LA1LG_0LD0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LE_0LA1RE_0RA1RG_0RD0LF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14278_01 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_0RA1LE_0LA1LG_1LB0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LE_0LA1RE_0RA1RG_1RB0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14278_02 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_0RA1LE_0LA1LG_1LB0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LE_0LA1RE_0RA1RG_1RB0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14278_03 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_0RA1LE_0LA1RG_0LD0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LE_0LA1RE_0RA1LG_0RD0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14278_04 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_0RC1LE_0LA1LG_0LD0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LE_0LC1RE_0RA1RG_0RD0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14278_05 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_0RC1LE_0LA1LG_0LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LE_0LC1RE_0RA1RG_0RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14278_06 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_0RC1LE_0LA1LG_0LD0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LE_0LC1RE_0RA1RG_0RD0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14278_07 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_---1LE_0LA0RE_1LG1LB_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_---1RE_0RA0LE_1RG1RB_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14278_08 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_---1LE_0LA0RE_1LG1LB_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_---1RE_0RA0LE_1RG1RB_1LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14278_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_1LG1LE_0LA0RE_0LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_1RG1RE_0RA0LE_0RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14278_10 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_1LG1LE_0LA0RE_0LD1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_1RG1RE_0RA0LE_0RD1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14278_11 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_1LG1LE_0LA0RE_0LD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_1RG1RE_0RA0LE_0RD1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14278_12 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_1LG1LE_0LA0RF_0LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_1RG1RE_0RA0LF_0RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14278_13 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_1LG1LE_0LA0RF_0LD1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_1RG1RE_0RA0LF_0RD1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14278_14 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD0RD_0RF0LE_0LC0LD_1RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
