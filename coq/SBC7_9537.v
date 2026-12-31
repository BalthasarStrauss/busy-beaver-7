(* SBC7_9537.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9537) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA0RG_0LF0LF_1LC1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA0LG_0RF0RF_1RC1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA0RG_0LF0RA_1LC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA0LG_0RF0LA_1RC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA0RG_0LF0RA_1LC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA0LG_0RF0LA_1RC0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA0RG_1RA0LF_1LC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA0LG_1LA0RF_1RC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA0RG_1RA0LF_1LC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA0LG_1LA0RF_1RC0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RE_0LF0LG_0LA0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LE_0RF0RG_0RA0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RE_0LF0LG_1LC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LE_0RF0RG_1RC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RE_0LF0LG_1LC0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LE_0RF0RG_1RC0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RE_0LF0RG_1LC0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LE_0RF0LG_1RC0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RE_0LF0RG_1LC0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LE_0RF0LG_1RC0LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RE_0LF1LG_1LC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LE_0RF1RG_1RC0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RE_0LF1RG_1LC0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LE_0RF1LG_1RC0LA_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9537_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RE_1LF0LB_0LG0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LE_1RF0RB_0RG0LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9537_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RE_1LF0LB_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LE_1RF0RB_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9537_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RG_0LF0LB_0LC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LG_0RF0RB_0RC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
