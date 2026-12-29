(* SBC7_7823.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7823) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7823_00 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RC_1LE1RG_0LB0LB_1RD1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7823_01 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RC_1LE1RG_0LB1RA_0RD1RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7823_02 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RC_1LE1RG_0LB1RB_0RD1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7823_03 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RC_1LE1RG_0LB1RE_0RD1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_7823_04 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RC_1LE1RG_0LF1RB_1LB1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7823_05 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RC_1LE1RG_0LF1RB_1RC1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7823_06 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RC_1LE1RG_0RB0LB_1RD0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7823_07 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RC_1LE1RG_0RF0LB_1RD0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7823_08 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RE_1LE1RG_0LB0RC_0RD0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7823_09 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RE_1LE1RG_0LB0RC_0RD1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7823_10 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RE_1LE1RG_0LB0RF_0RD0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7823_11 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RE_1LE1RG_0LB0RF_0RD1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7823_12 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD---_1LF0RE_0LA0RD_0LE1RG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RF_1RD---_1RF0LE_0RA0LD_0RE1LG_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7823_13 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD0RA_1LF0RE_0LA0RD_0LE1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RF_1RD0LA_1RF0LE_0RA0LD_0RE1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7823_14 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD0RB_0LA0LE_1LG1LC_0RA0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RF_1RD0LB_0RA0RE_1RG1RC_0LA0RD_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
