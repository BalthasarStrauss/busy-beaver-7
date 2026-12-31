(* SBC7_9538.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9538) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RG_0LF0LB_1LC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LG_0RF0RB_1RC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RG_0LF0LB_1RA0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LG_0RF0RB_1LA0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RG_0LF0RA_1LC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LG_0RF0LA_1RC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RG_0LF0RA_1LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LG_0RF0LA_1RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RG_0LF0RA_1LC1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LG_0RF0LA_1RC1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RG_1RA0LF_1LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LG_1LA0RF_1RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9538_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9538_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_0RG---_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_0LG---_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_1LG---_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_1RG---_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_1LG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_1RG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9538_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_1LG---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_1RG---_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_1LG---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_1RG---_0LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_1LG---_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_1RG---_1RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9538_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
