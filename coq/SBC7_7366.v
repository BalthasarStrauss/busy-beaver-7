(* SBC7_7366.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7366) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7366_00 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_1RB1RF_0RG0RE_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7366_01 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LD_1RE0LA_1RF0RE_0RA0RG_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7366_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LD_1RE0LA_1RF0RE_0RA0RG_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7366_03 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_0RE0LG_1RF1RE_0RA0RC_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7366_04 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_0RE1RA_1RF1RE_0RA0RC_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7366_05 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_0RE1RA_1RF1RE_0RA0RC_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7366_06 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_0RE1RA_1RF1RE_0RA0RC_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7366_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_1RE0LC_1RF0RE_0RA0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7366_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE0LG_1RF1LC_0RC0LG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE0RG_1LF1RC_0LC0RG_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7366_09 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE0LG_1RF1RB_0RC0LG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE0RG_1LF1LB_0LC0RG_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7366_10 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE0RD_1RF1LG_0RC0LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7366_11 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1LF_1RF1LG_0RC0LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7366_12 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RF_1RC1LG_0RC0LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LF_1LC1RG_0LC0RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7366_13 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RF_1RF1LB_0RC0RG_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LF_1LF1RB_0LC0LG_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7366_14 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RF_1RF1LG_0RC0LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LF_1LF1RG_0LC0RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
