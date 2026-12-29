(* SBC7_5206.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5206) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5206_00 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RF1LD_1LE1LC_0LC1RG_0RD0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_1LF1RD_1RE1RC_0RC1LG_0LD0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5206_01 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RF1LD_1LE1RF_0LC1RG_0RD0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_1LF1RD_1RE1LF_0RC1LG_0LD0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5206_02 : ~halts (TM_from_str "1RB0RC_1LA0LF_---0LD_1LE1RF_1LA0RG_0RE1RG_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5206_03 : ~halts (TM_from_str "1RB0RC_1LA0LF_---1RD_0RE0LB_1RF0RA_1LB1LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_---1LD_0LE0RB_1LF0LA_1RB1RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5206_04 : ~halts (TM_from_str "1RB0RC_1LA0LF_---1RD_0RE1RD_1LE1LB_1LB1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_---1LD_0LE1LD_1RE1RB_1RB1RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5206_05 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LF0RD_0RE0RG_1LC1RF_1RD1LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5206_06 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LF0RD_0RE1LA_1LC1RF_1RD0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5206_07 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LG1LD_0LE---_1LB1LC_0LE0RG_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RG1RD_0RE---_1RB1RC_0RE0LG_1LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5206_08 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LG1LD_0LE0RB_1LB1LC_---0RG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RG1RD_0RE0LB_1RB1RC_---0LG_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5206_09 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LG1LD_0LE0RG_1LB1LC_---0RG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RG1RD_0RE0LG_1RB1RC_---0LG_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5206_10 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LG1LD_0LE1RB_1LB1LC_---0RG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RG1RD_0RE1LB_1RB1RC_---0LG_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5206_11 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RD0LD_1LE1RF_1LA0RC_0RE1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5206_12 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RD0LD_1LE1RG_1LA0RC_---1RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5206_13 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RD0RC_0RE1LB_1LB1RG_---0LG_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5206_14 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RD0RC_0RE1LB_1LC1RG_---0LG_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
