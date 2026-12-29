(* SBC7_5310.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5310) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5310_00 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RF1LD_0LE1LC_1RC1LD_---1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5310_01 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RF1LD_0LE1LC_1RC1LD_---1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5310_02 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RF1LD_0LE1LC_1RC1LD_---1RG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5310_03 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RF1LD_0LE1LC_1RC1LD_---1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5310_04 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RF1LD_0LE1LC_1RC1LD_---1RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5310_05 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RF1LD_0LE1RG_1RC1LD_---1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5310_06 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RF1LD_0LE1RG_1RC1LD_---1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5310_07 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RF1LD_0LE1RG_1RC1LD_---1RG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5310_08 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RF1LD_0LE1RG_1RC1LD_---1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5310_09 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RG0LD_0RA0LF_1RC1LF_0LE1LC_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5310_10 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RA0LD_0LB0LF_0LA1RA_1LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LA0RD_0RB0RF_0RA1LA_1RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5310_11 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RA0LD_0LB0LF_0LA1RE_1LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LA0RD_0RB0RF_0RA1LE_1RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5310_12 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RA0LD_0LB0LF_0RA1RA_1LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LA0RD_0RB0RF_0LA1LA_1RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5310_13 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RA1LD_0LE0LB_0LF0RC_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LA1RD_0RE0RB_0RF0LC_1LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5310_14 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RA1LD_0LE0RF_0LF0RC_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LA1RD_0RE0LF_0RF0LC_1LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
