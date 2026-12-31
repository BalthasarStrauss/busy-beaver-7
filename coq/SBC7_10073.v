(* SBC7_10073.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10073) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10073_00 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RC_1LE1RG_0LB1LC_0RD1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10073_01 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RG_1LE0RB_0LA0LD_0RE0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10073_02 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RG_1LE0RE_0LA0LF_1LE0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10073_03 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD0RB_1RE1RD_1LA---_1LB1LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD0LB_1LE1LD_1RA---_1RB1RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10073_04 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD0RB_1RE1RD_1LA---_1LB1LG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD0LB_1LE1LD_1RA---_1RB1RG_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10073_05 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD0RG_1RE1RD_1LA---_1LB1LG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD0LG_1LE1LD_1RA---_1RB1RG_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=110 d1a=1001 *)
Lemma sbc7_10073_06 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LA_1LE0RC_1RD0LB_---1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RA_1RE0LC_1LD0RB_---1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [1;1;0] [1;1;1] [1;0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10073_07 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0RB_1RE1RD_1LA---_1LB1LG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0LB_1LE1LD_1RA---_1RB1RG_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10073_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0RG_1RE1RD_1LA---_1LB1LG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0LG_1LE1LD_1RA---_1RB1RG_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10073_09 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LC_0LE1RG_---1LB_0RD1RD_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10073_10 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LC_0LE1RG_0RA1LB_---1RD_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10073_11 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LC_1LC1RE_1RF0RD_0RG0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10073_12 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LC0RD_1RE---_0LA1RG_0LE1LA_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10073_13 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LC1RD_1RE---_1LF0RB_0LA0LB_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10073_14 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LC1RD_1RE---_1LF0RB_0LA0LB_1RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.
