(* SBC7_14238.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14238) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14238_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RG0LD_1RE1LG_0RB---_0LD1LE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LG0RD_1LE1RG_0LB---_0RD1RE_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14238_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_0RE---_0LC1LA_1LC1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0RD_0LE---_0RC1RA_1RC1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14238_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0RD_1RB1LE_0LC---_1LC1RG_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0LD_1LB1RE_0RC---_1RC1LG_0RG1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14238_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0RD_1RB1LE_0LC---_1LC1RG_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0LD_1LB1RE_0RC---_1RC1LG_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14238_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0RD_1RB1LE_0LC1RE_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0LD_1LB1RE_0RC1LE_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14238_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA1RD_---1LE_0RG0LC_1LC1RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA1LD_---1RE_0LG0RC_1RC1LG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14238_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LB0LD_1LE0RA_1LA0RB_0LC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RB0RD_1RE0LA_1RA0LB_0RC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14238_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LB0LD_1LE0RA_1LA1LC_0LC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RB0RD_1RE0LA_1RA1RC_0RC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14238_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LC1LD_1RC1LE_1LA---_0LD0RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RC1RD_1LC1RE_1RA---_0RD0LG_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14238_09 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LC1LD_1RC1LE_1LA---_0LD0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RC1RD_1LC1RE_1RA---_0RD0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14238_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LC1LD_1RC1LE_1LA---_0LD0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RC1RD_1LC1RE_1RA---_0RD0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14238_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LD0LB_0RE---_0LA0RF_0LG1RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RD0RB_0LE---_0RA0LF_0RG1LA_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14238_12 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LD0LB_0RE---_0LA0RF_0LG1RA_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RD0RB_0LE---_0RA0LF_0RG1LA_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14238_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LD0LB_0RE---_1LG0RF_0LE1RA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RD0RB_0LE---_1RG0LF_0RE1LA_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14238_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LD0LB_1LE---_1RF1LG_0LE1RA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RD0RB_1RE---_1LF1RG_0RE1LA_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
