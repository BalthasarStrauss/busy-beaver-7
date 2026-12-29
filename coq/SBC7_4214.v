(* SBC7_4214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4214_00 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LG_1RE0RC_1RF1RB_0LB0LC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4214_01 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LG_1RE0RC_1RF1RB_0LB0LC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4214_02 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LG_1RE0RC_1RF1RB_0LB0LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4214_03 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_0RE0LF_1LA1RG_0LB0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4214_04 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_0RE0LF_1LA1RG_0LB0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4214_05 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_0RE0LF_1LA1RG_0LB0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4214_06 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_0RE0LF_1LA1RG_0LB1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4214_07 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_0RE0LF_1RF1RG_0LB0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4214_08 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_1LE1RC_0LB---_1LG0LE_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LC_1RE1LC_0RB---_1RG0RE_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4214_09 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_1LE1RC_0LB---_1LG0LE_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LC_1RE1LC_0RB---_1RG0RE_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4214_10 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_1LE1RC_0LB---_1LG0LE_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LC_1RE1LC_0RB---_1RG0RE_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4214_11 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_1LE1RC_0LB---_1LG0LE_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LC_1RE1LC_0RB---_1RG0RE_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4214_12 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_1LE1RG_0LB---_1LD0LE_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LC_1RE1LG_0RB---_1RD0RE_0LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4214_13 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_1RE0LE_1LA1RG_0LB0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4214_14 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_1RE0LE_1LA1RG_0LB0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
