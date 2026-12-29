(* SBC7_5992.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5992) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_5992_00 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LA_0LB1RC_0LB1RF_0RD0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_5992_01 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LA_0LB1RC_0LB1RF_0RD0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_5992_02 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LA_0LB1RC_0LC1RF_0RD0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_5992_03 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LA_0LB1RC_0RD1RF_0RD0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_5992_04 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LA_0LB1RC_1LB1RF_0RD0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_5992_05 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LA_0LB1RC_1LC1RF_0RD0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5992_06 : ~halts (TM_from_str "1RB0RE_1LC1LE_---0LD_1LA0LF_1LE1RA_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_---0RD_1RA0RF_1RE1LA_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5992_07 : ~halts (TM_from_str "1RB0RE_1LC1LE_---0LD_1LA0LF_1LE1RA_1LD1LG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_---0RD_1RA0RF_1RE1LA_1RD1RG_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5992_08 : ~halts (TM_from_str "1RB0RE_1LC1LE_---0LD_1LA0LF_1RA1RA_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_---0RD_1RA0RF_1LA1LA_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5992_09 : ~halts (TM_from_str "1RB0RE_1LC1LE_---0LD_1LA0LF_1RA1RA_1LD1LG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_---0RD_1RA0RF_1LA1LA_1RD1RG_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5992_10 : ~halts (TM_from_str "1RB0RE_1LC1LE_---0LD_1RA0LF_1RA1RE_1LD1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_---0RD_1LA0RF_1LA1LE_1RD1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_5992_11 : ~halts (TM_from_str "1RB0RE_1LC1LE_---0LD_1RA0LF_1RA1RE_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_---0RD_1LA0RF_1LA1LE_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5992_12 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LC0LD_1LA0LF_1LE1RA_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0RC0RD_1RA0RF_1RE1LA_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5992_13 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LC0LD_1LA0LF_1RA1RA_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0RC0RD_1RA0RF_1LA1LA_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_5992_14 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LD0LC_1LE1RB_1RF0LA_---0RG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0RD0RC_1RE1LB_1LF0RA_---0LG_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.
