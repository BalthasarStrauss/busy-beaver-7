(* SBC7_3093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3093_00 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB1LF_0LA1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB1RF_0RA1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3093_01 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB1LG_0LA1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB1RG_0RA1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3093_02 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB1LG_0LA1RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB1RG_0RA1LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3093_03 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB1LG_0LA1RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB1RG_0RA1LD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3093_04 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB1LG_0LA1RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB1RG_0RA1LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3093_05 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB1LG_0LA1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB1RG_0RA1LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3093_06 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB1LG_0LA1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB1RG_0RA1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3093_07 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LB_1LB1RG_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RB_1RB1LG_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3093_08 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LG_1LB1LD_0LA1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RG_1RB1RD_0RA1LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3093_09 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC1LG_1LB1LF_0LA1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC1RG_1RB1RF_0RA1LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3093_10 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LE0RD_1RC1RD_0RA1LF_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RE0LD_1LC1LD_0LA1RF_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3093_11 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_0RC---_1LA0RF_0LG1LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3093_12 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_0RC---_1LA1RA_---0LG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3093_13 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_0RC---_1LA1RA_---1LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3093_14 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_0RC---_1LA1RA_---1LG_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
