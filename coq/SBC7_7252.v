(* SBC7_7252.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7252) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_00 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RF_1LB1RA_0RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_01 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RF_1LB1RA_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_02 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RF_1LB1RD_0RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7252_03 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RF_1LB1RD_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_04 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RG_1LB1RF_---1LB_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_05 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RG_1LB1RF_---1LB_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_06 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RG_1LB1RF_---1RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_07 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RG_1LB1RF_---1RG_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7252_08 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RG_1RC1RF_---1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7252_09 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RG_1RF1RA_1RA---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7252_10 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RG_1RF1RD_1LA---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_11 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RG_1RF1RD_1RA---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_12 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_1LD1RE_0RC0RF_1LB1RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_13 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_1LD1RE_0RC0RF_1LB1RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7252_14 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_1LE1LG_---1RF_0RC0RG_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.
