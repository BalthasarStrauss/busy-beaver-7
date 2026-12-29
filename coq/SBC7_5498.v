(* SBC7_5498.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5498) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5498_00 : ~halts (TM_from_str "1RB0RC_1RC1RG_1RD0LD_1LE1RE_0RA0LF_1LA1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5498_01 : ~halts (TM_from_str "1RB0RC_1RC1RG_1RD0LD_1LE1RE_0RA0LF_1LA1RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5498_02 : ~halts (TM_from_str "1RB0RC_1RC1RG_1RD0RB_1LE0LF_1RA0LF_1LD1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5498_03 : ~halts (TM_from_str "1RB0RC_1RC1RG_1RD0RB_1LE0LF_1RA1RF_1LD1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5498_04 : ~halts (TM_from_str "1RB0RC_1RC1RG_1RD0RB_1LE0LF_1RA1RF_1RF1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5498_05 : ~halts (TM_from_str "1RB0RD_0LB0LC_0LD---_1RE1LF_0RF0LA_1LG1RE_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_0RD---_1LE1RF_0LF0RA_1RG1LE_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5498_06 : ~halts (TM_from_str "1RB0RD_0LB0LC_0LD0LG_1RE1LF_0RF0LA_1LC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_0RD0RG_1LE1RF_0LF0RA_1RC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5498_07 : ~halts (TM_from_str "1RB0RD_0LB0LC_0LD0LG_1RE1LF_0RF0LA_1LC1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_0RD0RG_1LE1RF_0LF0RA_1RC1LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5498_08 : ~halts (TM_from_str "1RB0RD_0LB0LC_0LD0RE_1RE1LF_0RF0LA_1LC1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_0RD0LE_1LE1RF_0LF0RA_1RC1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5498_09 : ~halts (TM_from_str "1RB0RD_0LB0LC_0LD0RG_1RE1LF_0RF0LA_1LC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_0RD0LG_1LE1RF_0LF0RA_1RC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5498_10 : ~halts (TM_from_str "1RB0RD_0LB0LC_0LD1RB_1RE1LF_0RF0LA_1LC1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_0RD1LB_1LE1RF_0LF0RA_1RC1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5498_11 : ~halts (TM_from_str "1RB0RD_0LB0LC_0LD1RG_1RE1LF_0RF0LA_1LC1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_0RD1LG_1LE1RF_0LF0RA_1RC1RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5498_12 : ~halts (TM_from_str "1RB0RD_0LB0LC_0LD1RG_1RE1LF_0RF0LA_1LC1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_0RD1LG_1LE1RF_0LF0RA_1RC1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5498_13 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LA1RD_0RE0LF_1LC0RC_1LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_1RA1LD_0LE0RF_1RC0LC_1RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5498_14 : ~halts (TM_from_str "1RB0RD_0LB0LC_1RD1LG_0RE---_0RF0RA_1LG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
