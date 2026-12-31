(* SBC7_11658.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11658) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_11658_00 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD0LF_1RE---_1LC1RA_0LG0RB_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11658_01 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD0RB_1RE1RA_1LA0LF_---1LG_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_02 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD1LF_1LE0RA_1LF---_1RD0LG_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_03 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD1LF_1LE0RA_1LF---_1RD0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_04 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD1LF_1LE0RA_1LF---_1RD1LG_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_05 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD1LF_1LE0RA_1LF0LG_1RD0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_06 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD1LF_1LE0RA_1LF1LG_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_07 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD1LF_1LE0RA_1LF1LG_1RD0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_08 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD1LF_1LE0RA_1LF1RG_1RD0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_09 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD1LF_1LE0RA_1LF1RG_1RD0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_10 : ~halts (TM_from_str "1RB1RE_0RC0RC_0RD1LG_1LE1RF_0LF---_1RC0LC_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11658_11 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD0RD_0LA0RE_0LF0LG_1LB1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD0LD_0RA0LE_0RF0RG_1RB1RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_12 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD0RD_1LA0RB_0LG0LF_---1LE_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD0LD_1RA0LB_0RG0RF_---1RE_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_13 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD0RG_1LA0RE_---0LF_0LD1LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD0LG_1RA0LE_---0RF_0RD1RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11658_14 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD0RG_1LA0RE_---0LF_0LD1LC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD0LG_1RA0LE_---0RF_0RD1RC_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
