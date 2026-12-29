(* SBC7_3092.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3092) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3092_00 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RA0LD_1LB0LG_0RF0RE_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_3092_01 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RA0LD_1LB0RA_0RF0RE_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3092_02 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RA0LD_1LB1RB_0RF0RE_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3092_03 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RA0RD_1LE---_0LF0RC_0RB1LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_1LA0LD_1RE---_0RF0LC_0LB1RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3092_04 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RA0RD_1LE---_0LF0RC_1RA1LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_1LA0LD_1RE---_0RF0LC_1LA1RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3092_05 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RA0RD_1LE---_0LF0RC_1RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_1LA0LD_1RE---_0RF0LC_1LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3092_06 : ~halts (TM_from_str "1RB0LE_0LC0LF_0LA0RD_1RE1LD_1LA0RG_---1LG_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_0RA0LD_1LE1RD_1RA0LG_---1RG_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3092_07 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC0LG_1LB1LD_0LA1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC0RG_1RB1RD_0RA1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3092_08 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC0LG_1LB1LF_0LA1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC0RG_1RB1RF_0RA1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3092_09 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC0RG_1LB1LD_0LA1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC0LG_1RB1RD_0RA1LD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3092_10 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB---_0LA1LG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB---_0RA1RG_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3092_11 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB0LG_0LA1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB0RG_0RA1LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3092_12 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB0LG_0LA1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB0RG_0RA1LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3092_13 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB0RA_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB0LA_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3092_14 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB0RA_0LA1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB0LA_0RA1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
