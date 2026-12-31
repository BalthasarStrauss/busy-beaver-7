(* SBC7_11507.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11507) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_00 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1RG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1LG_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_01 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_02 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_03 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_0LE0RF_0RF0LB_1LB1RG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LG1RD_0RE0LF_0LF0RB_1RB1LG_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_11507_04 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_1RA0LA_0LF0RG_1RG1LF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11507_05 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_1RA0LF_0RD0RA_0LC1RC_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_06 : ~halts (TM_from_str "1RB1RE_0LC0LA_1LE0LD_1LA0RB_0RF0LG_1LD0RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RA_1RE0RD_1RA0LB_0LF0RG_1RD0LD_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11507_07 : ~halts (TM_from_str "1RB1RE_0LC0LA_1LF0LD_1LA0RE_0RF0LG_1LD0RD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RA_1RF0RD_1RA0LE_0LF0RG_1RD0LD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_08 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF---_1RG0RD_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_09 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF---_1RG0RD_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_10 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF---_1RG0RD_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_11 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF---_1RG0RD_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_12 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF0LB_1RG0RD_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_13 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF0LB_1RG0RD_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11507_14 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF0LC_1RG0RD_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
