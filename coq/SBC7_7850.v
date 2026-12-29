(* SBC7_7850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_7850_00 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LA1RD_0RE1LD_1RB0RF_0RC0LB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7850_01 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0LD_1RE0RD_1LF1RB_---0LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_0RD0RD_1LE0LD_1RF1LB_---0RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7850_02 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0LD_1RE0RD_1LF1RB_0LA0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_0RD0RD_1LE0LD_1RF1LB_0RA0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7850_03 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0LD_1RE0RD_1LF1RB_0LA0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_0RD0RD_1LE0LD_1RF1LB_0RA0RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7850_04 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0RA_1RE0RD_1LF1RB_---0LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_0RD0LA_1LE0LD_1RF1LB_---0RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7850_05 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0RB_1RE0RD_1LF1RB_---0LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_0RD0LB_1LE0LD_1RF1LB_---0RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7850_06 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0RB_1RE0RD_1LF1RB_0LA0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_0RD0LB_1LE0LD_1RF1LB_0RA0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7850_07 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0RE_1RE1LE_1RA0LF_0RA1LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7850_08 : ~halts (TM_from_str "1RB1LC_1RC1RG_0RD0LF_0LE---_0LF0RB_1RA1LF_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7850_09 : ~halts (TM_from_str "1RB1LC_1RC1RG_0RD0LF_1LE---_0LF0RB_1RA1LF_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7850_10 : ~halts (TM_from_str "1RB1LC_1RC1RG_0RD0LF_1LE---_1RC0RB_1RA1LF_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7850_11 : ~halts (TM_from_str "1RB1LC_1RC1RG_0RD0LF_1RE---_0LF0RB_1RA1LF_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7850_12 : ~halts (TM_from_str "1RB1LC_1RC1RG_0RD0LF_1RE1RA_1LA1RA_0LA1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7850_13 : ~halts (TM_from_str "1RB1LC_1RC1RG_0RD0LF_1RE1RA_1LA1RA_0LA1LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7850_14 : ~halts (TM_from_str "1RB1LC_1RC1RG_0RD0LF_1RE1RA_1LC1RA_0LA1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.
