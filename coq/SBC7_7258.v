(* SBC7_7258.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7258) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7258_00 : ~halts (TM_from_str "1RB1LB_0LC1RE_0LD1LC_1RA0LB_1RF0RG_0RD---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_7258_01 : ~halts (TM_from_str "1RB1LB_0LC1RE_0LG1LD_1LA---_1LC1LF_0LB0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LE_0RG1RD_1RA---_1RC1RF_0RB0LG_1LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7258_02 : ~halts (TM_from_str "1RB1LB_0LC1RE_0LG1LD_1LA---_1LC1LF_1LC0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LE_0RG1RD_1RA---_1RC1RF_1RC0LG_1LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7258_03 : ~halts (TM_from_str "1RB1LB_0LC1RE_0RD1LB_0LE0RF_1RF0LA_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_7258_04 : ~halts (TM_from_str "1RB1LB_0LC1RE_0RD1LD_1LA0RG_1LF1RC_---0RA_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7258_05 : ~halts (TM_from_str "1RB1LB_0LC1RE_0RF1RD_1LB1RC_1RG0LA_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7258_06 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0LD_0RE1RC_0RB1RF_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7258_07 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0LD_0RE1RE_0RB1RF_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7258_08 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0LD_1LA0RF_1LD1LF_---0RG_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LE_1RA0RD_1RA0LF_1RD1RF_---0LG_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7258_09 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LC0RB_0RB1RF_0RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7258_10 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LC0RB_0RB1RF_0RD0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7258_11 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LC1LE_0RB1RF_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7258_12 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LC1LE_0RB1RF_0RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7258_13 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LC1RE_0RB1RF_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7258_14 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LC1RE_0RB1RF_0RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
