(* SBC7_7113.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7113) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_7113_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LF0LD_1LE---_0LC0RF_0RG0LE_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RF0RD_1RE---_0RC0LF_0LG0RE_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_7113_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LF0LD_1LE---_0LC0RF_0RG0LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RF0RD_1RE---_0RC0LF_0LG0RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7113_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LF1LD_0LE1RC_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RF1RD_0RE1LC_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_7113_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LF1LD_1LE0LC_0RD---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RF1RD_1RE0RC_0LD---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7113_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RD_0RA0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LD_0LA0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7113_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RD_0RA0LB_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LD_0LA0RB_0LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7113_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RD_0RA0LB_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LD_0LA0RB_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7113_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RD_0RA0LB_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LD_0LA0RB_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7113_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RF_0RA0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LF_0LA0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7113_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RF_0RA0LB_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LF_0LA0RB_0LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7113_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RF_0RA0LB_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LF_0LA0RB_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7113_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RF_0RA0LB_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LF_0LA0RB_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7113_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RG_0RA0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LG_0LA0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7113_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RG_0RA0LB_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LG_0LA0RB_0LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7113_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF0RG_0RA0LB_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF0LG_0LA0RB_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
