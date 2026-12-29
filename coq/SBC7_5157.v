(* SBC7_5157.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5157) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5157_00 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RA0RD_0RE---_1LF1RA_0LC1RA_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5157_01 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RA0RD_1RE1RA_1RF---_0LB1RA_0LD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5157_02 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RA0RD_1RE1RA_1RF---_0LG1RA_0LD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_5157_03 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE0LD_1LB0RC_0RF---_1RG1RA_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LE0RD_1RB0LC_0LF---_1LG1LA_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_5157_04 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE1LD_0LB0RD_1RF---_0RA0LA_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5157_05 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE1LD_1LB0LF_0RD0LA_0RC---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LE1RD_1RB0RF_0LD0RA_0LC---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5157_06 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE1LD_1LB1RE_0RD1RF_0LF0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LE1RD_1RB1LE_0LD1LF_0RF0RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5157_07 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE1LD_1LB1RF_0LD---_0RD0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LE1RD_1RB1LF_0RD---_0LD0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5157_08 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RF1LD_1LE1LC_0LC1RB_0RD0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LF1RD_1RE1RC_0RC1LB_0LD0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5157_09 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RF1LD_1LE1RF_0LC0RB_0RD0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LF1RD_1RE1LF_0RC0LB_0LD0RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5157_10 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RF1LD_1LE1RF_0LC1RB_0RD0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LF1RD_1RE1LF_0RC1LB_0LD0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_5157_11 : ~halts (TM_from_str "1RB0RC_0LC0RA_0LD1LC_1RE1LB_0RF---_0RG0LC_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LA_0RD1RC_1LE1RB_0LF---_0LG0RC_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5157_12 : ~halts (TM_from_str "1RB0RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5157_13 : ~halts (TM_from_str "1RB0RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5157_14 : ~halts (TM_from_str "1RB0RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
