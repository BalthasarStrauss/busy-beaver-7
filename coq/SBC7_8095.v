(* SBC7_8095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8095_00 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1LB0LF_---1LG_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1RB0RF_---1RG_1LD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8095_01 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1LB0LF_---1LG_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1RB0RF_---1RG_1LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8095_02 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1RA0LF_---0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1LA0RF_---0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8095_03 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1RA0LF_---1LG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1LA0RF_---1RG_1LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8095_04 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1RA0LF_---1LG_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1LA0RF_---1RG_1LD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8095_05 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1RA0LF_---1LG_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1LA0RF_---1RG_1LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8095_06 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_1LE0LA_1RG0LF_---0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1LA_1RE0RA_1LG0RF_---0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_8095_07 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD0RF_1LE1RG_0LA0LA_1RC1RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_8095_08 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD0RF_1LE1RG_0LA0LA_1RC1RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8095_09 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD1RE_0LA0RG_0RF0RD_1LA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8095_10 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD1RE_0LA0RG_0RF1RD_1LA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8095_11 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD1RE_0LA1LB_0RF0LA_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8095_12 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD1RE_0LA1LB_0RF0RG_1LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8095_13 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD1RE_0LA1RE_0RF0LA_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8095_14 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD1RE_0LA1RE_0RF0RG_1LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
