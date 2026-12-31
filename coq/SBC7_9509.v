(* SBC7_9509.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9509) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9509_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LD_1RA1RB_0LC1LF_0RB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RD_1LA1LB_0RC1RF_0LB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9509_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_0RE0LB_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_0LE0RB_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_9509_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_0RE0LF_1LF0RC_0LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_0LE0RF_1RF0LC_0RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_9509_03 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_0RE0LF_1LF0RC_0LG---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_0LE0RF_1RF0LC_0RG---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9509_04 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_0RE0RC_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_0LE0LC_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9509_05 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_0RE0RC_1LF0RC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_0LE0LC_1RF0LC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9509_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_0RE0RE_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_0LE0LE_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9509_07 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_0RE1LD_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_0LE1RD_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_9509_08 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_0RE1LD_1LF0RC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_0LE1RD_1RF0LC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9509_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_0RE1RA_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_0LE1LA_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_9509_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_0RE1RA_1LF0RC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_0LE1LA_1RF0LC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9509_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1RB_1LB0RE_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1LB_1RB0LE_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_9509_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LB1RB_0RE0RC_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RB1LB_0LE0LC_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9509_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LB1RB_0RE0RC_1LF0RC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RB1LB_0LE0LC_1RF0LC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9509_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LB1RB_0RE1LD_1LF0RC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RB1LB_0LE1RD_1RF0LC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.
