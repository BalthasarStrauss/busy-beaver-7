(* SBC7_10675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10675_00 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RF0RE_0RD---_0LA0RG_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10675_01 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RF0RE_0RD---_1LC0RG_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10675_02 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RF0RE_0RD---_1LC0RG_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10675_03 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RF0RD_0RF1LE_0LB---_0LA0RG_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_10675_04 : ~halts (TM_from_str "1RB1RB_1LC0LC_1LG0RD_1RF1RE_1LA0LB_0RC---_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RC_1RG0LD_1LF1LE_1RA0RB_0LC---_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10675_05 : ~halts (TM_from_str "1RB1RB_1LC0LD_0RF1RD_1RC1LE_1LG0LF_0RA0RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10675_06 : ~halts (TM_from_str "1RB1RB_1LC0LD_1LD0RD_0LE0RE_1RF1LG_0RC1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RD_1RD0LD_0RE0LE_1LF1RG_0LC1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10675_07 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF0LB_0RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10675_08 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF1LA_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10675_09 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF1RA_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10675_10 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF1RC_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10675_11 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF1RC_0RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10675_12 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF1RC_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10675_13 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10675_14 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
