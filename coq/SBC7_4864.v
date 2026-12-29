(* SBC7_4864.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4864) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4864_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1RE1LC_1RF0LC_1RB1LE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_0LE1LG_1LF0RB_1RE---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_0RE1RG_1RF0LB_1LE---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_02 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1LE0RE_0LF0LA_1LG---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1RE0LE_0RF0RA_1RG---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1LE0RE_0LF0LD_1LG---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1RE0LE_0RF0RD_1RG---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1LE1LG_0LF0LA_0RA---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1RE1RG_0RF0RA_0LA---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1LE1LG_0LF0LA_1LG---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1RE1RG_0RF0RA_1RG---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1LE1LG_0LF0LA_1RC---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1RE1RG_0RF0RA_1LC---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1LE1LG_0LF0LD_0RA---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1RE1RG_0RF0RD_0LA---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_08 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1LE1LG_0LF0LD_1LG---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1RE1RG_0RF0RD_1RG---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1LE1LG_0LF0LD_1RC---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1RE1RG_0RF0RD_1LC---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1LE1LG_1LF0LA_1RE---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1RE1RG_1RF0RA_1LE---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4864_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1LE1LG_1LF0LD_1RE---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1RE1RG_1RF0RD_1LE---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_4864_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1RE0LF_0RF---_1RA0RD_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1LE0RF_0LF---_1LA0LD_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4864_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1RC_0RA1RE_1LF0LF_1LB1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD1LC_0LA1LE_1RF0RF_1RB1RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4864_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1RC_1RF1RE_1LF0LF_1LB1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD1LC_1LF1LE_1RF0RF_1RB1RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
