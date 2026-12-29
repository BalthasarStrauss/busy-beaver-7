(* SBC7_7449.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7449) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7449_00 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC1LB_0LA1RF_---0LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC1RB_0RA1LF_---0RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7449_01 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_1LA0LD_1RF1LE_1RG1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7449_02 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RD1LB_0RE0LG_1RA1RC_---0LA_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7449_03 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RD1LB_0RE0LG_1RA1RC_0RD0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7449_04 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RD1LC_---0LE_0RB1LA_1RG1LC_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7449_05 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RD1LC_---0LE_0RB1LA_1RG1RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7449_06 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RG0LD_1LE---_1LA1RB_0RC1RB_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7449_07 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LD1LB_1RD1RE_0RF0LC_1RA0RD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7449_08 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LD1LB_1RD1RE_0RF0LG_1RA0RD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7449_09 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LD1LB_1RD1RE_0RF0RB_1RA0RD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7449_10 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LE1RD_0RC1LF_0RF0LG_1LG0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LG_0RE1LD_0LC1RF_0LF0RG_1RG0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_7449_11 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LE1RD_1LE1LB_0LG1LF_1LA---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LG_0RE1LD_1RE1RB_0RG1RF_1RA---_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_7449_12 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LE1RD_1LE1LB_1LA0LF_0RD---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LG_0RE1LD_1RE1RB_1RA0RF_0LD---_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7449_13 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LG1RD_0RE---_1LF1RB_0LA0RF_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LG_0RG1LD_0LE---_1RF1LB_0RA0LF_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7449_14 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RC1RD_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
