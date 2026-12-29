(* SBC7_3812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3812_00 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_1LA0RC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3812_01 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_1LA0RF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3812_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LD_1RG0RC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3812_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LF_0RB0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3812_04 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LF_0RB0RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3812_05 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LF_0RB0RC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3812_06 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LF_1LA0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3812_07 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LF_1LA0RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3812_08 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LF_1LA0RC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3812_09 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LF_1LA0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3812_10 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LF_1LA0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3812_11 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC0LF_1LA0RF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3812_12 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB1RG_1RC1RG_0RB0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3812_13 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB0RA_1LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB0LA_1RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3812_14 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB0RE_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB0LE_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
