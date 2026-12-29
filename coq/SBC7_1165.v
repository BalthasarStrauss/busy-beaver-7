(* SBC7_1165.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1165) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1165_00 : ~halts (TM_from_str "1RB0LA_1RC0RC_0RD0LF_1LE0RA_1RC1LC_---1LG_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1165_01 : ~halts (TM_from_str "1RB0LA_1RC0RE_1RD---_1LE1RB_1RA1LF_1LG0LE_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LE_1LD---_1RE1LB_1LA1RF_1RG0RE_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1165_02 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LF_1LE1LD_0LF0LC_1LG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RF_1RE1RD_0RF0RC_1RG0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1165_03 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LF_1LE1LD_1RB0LC_0RG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RF_1RE1RD_1LB0RC_0LG0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1165_04 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LF_1LE1LD_1RB0LF_0RG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RF_1RE1RD_1LB0RF_0LG0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1165_05 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LF_1LE1LD_1RB0LF_1RG0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RF_1RE1RD_1LB0RF_1LG0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1165_06 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LF_1LE1LD_1RB0LG_---0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RF_1RE1RD_1LB0RG_---0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1165_07 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LG_1LE1LD_1RB0LG_---0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RG_1RE1RD_1LB0RG_---0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1165_08 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LG_1LE1LD_1RB0LG_---0RA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RG_1RE1RD_1LB0RG_---0LA_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_1165_09 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1LD_0RB0LE_1RA1LA_1RG---_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_1165_10 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0LE_0RC1LD_1LF0RA_1RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0RE_0LC1RD_1RF0LA_1LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1165_11 : ~halts (TM_from_str "1RB0LA_1RC1LB_0LD1RG_1RF0LE_---1LD_0RA1RA_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1165_12 : ~halts (TM_from_str "1RB0LA_1RC1LD_0LB0RF_1LE0RB_0RA0LD_1RG---_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=001110 d1a=- *)
Lemma sbc7_1165_13 : ~halts (TM_from_str "1RB0LA_1RC1LD_1RD0LE_0LC0RG_0LF1LC_1LA---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [0;0;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1165_14 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD---_1LE1RG_0LB1RF_0RB0LG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
