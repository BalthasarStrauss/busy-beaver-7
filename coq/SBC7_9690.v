(* SBC7_9690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9690_00 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LA1RD_0RE---_1LC1RB_0LG0RE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_0RA1LD_0LE---_1RC1LB_0RG0LE_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9690_01 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LA1RD_0RE0LB_1LC0RC_1LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_0RA1LD_0LE0RB_1RC0LC_1RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9690_02 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LA1RD_0RE0LC_1LC0RC_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_0RA1LD_0LE0RC_1RC0LC_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9690_03 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LD1LC_1RE1RG_1RA0LA_---1RD_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9690_04 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LD1RD_0RE0RF_1LF1RA_0LA0RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9690_05 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LE0RD_1RE1RG_1RF0RB_1LA0LC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_9690_06 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LG0RD_0RE0RC_0RF0LF_1LB0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_0RG0LD_0LE0LC_0LF0RF_1RB0LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_9690_07 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LG0RD_0RE1LE_0RF0LF_1LB0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_0RG0LD_0LE1RE_0LF0RF_1RB0LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9690_08 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RC1RD_0RE0LG_1LF1RA_0LA1LC_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9690_09 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RC1RD_0RE0LG_1LF1RA_0LA1LC_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9690_10 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RC1RD_0RE0LG_1LF1RA_0LA1LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9690_11 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RE1RD_0RE---_1LF1RA_0LA0RG_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9690_12 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RE1RD_0RE0LG_1LF1RA_0LA1RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9690_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RF1RD_0RE---_1LF1RC_0LA1RG_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_9690_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RF1RD_0RE---_1LF1RC_0LA1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A C G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
