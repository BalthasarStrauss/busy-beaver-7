(* SBC7_7448.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7448) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=111111 d1a=- *)
Lemma sbc7_7448_00 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LD0RD_1LE0LC_1LA1LB_---0RG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RD0LD_1RE0RC_1RA1RB_---0LG_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=111111 d1a=- *)
Lemma sbc7_7448_01 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LD0RD_1LE0RE_1LA1LB_---0RG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RD0LD_1RE0LE_1RA1RB_---0LG_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7448_02 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE0LD_0RB---_1RB1LB_1RG1RB_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE0RD_0LB---_1LB1RB_1LG1LB_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7448_03 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE0LD_1LE---_1RB1LB_1RG1RB_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE0RD_1RE---_1LB1RB_1LG1LB_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_7448_04 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1LD_0RA1RD_1RB0LG_1RF1RE_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7448_05 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC0LB_0LA1RG_0RE0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC0RB_0RA1LG_0LE0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7448_06 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC0LB_0LA1RG_1LD0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC0RB_0RA1LG_1RD0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7448_07 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC0LB_0LA1RG_1RB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC0RB_0RA1LG_1LB0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7448_08 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC0LB_0LA1RG_1RD0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC0RB_0RA1LG_1LD0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7448_09 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC0LE_0LA0RA_0LF0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC0RE_0RA0LA_0RF0LG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7448_10 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC0LE_0LA0RA_0LG---_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC0RE_0RA0LA_0RG---_1RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_7448_11 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC1LB_0LA0LG_1LG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC1RB_0RA0RG_1RG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7448_12 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC1LB_0LA0RG_0LE0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC1RB_0RA0LG_0RE0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7448_13 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC1LB_0LA0RG_0LE1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC1RB_0RA0LG_0RE1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7448_14 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC1LB_0LA0RG_0LE1RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC1RB_0RA0LG_0RE1LD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
