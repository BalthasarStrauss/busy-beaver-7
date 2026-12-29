(* SBC7_3958.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3958) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_3958_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_0LE1LF_1LA0RA_1RG1LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_0RE1RF_1RA0LA_1LG1RC_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_3958_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1RD_1RF0LE_0LF0RD_1LG0RB_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_---1LD_1LF0RE_0RF0LD_1RG0LB_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3958_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LA1RD_---1RE_1LA0RA_0LE0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0RA1LD_---1LE_1RA0LA_0RE0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3958_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LD0LC_1LE0LA_1LF0RG_0RE---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0RD0RC_1RE0RA_1RF0LG_0LE---_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3958_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LE0RD_1LG1RE_1LA0RA_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0RE0LD_1RG1LE_1RA0LA_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_3958_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LE1LD_0LB1LF_0RA---_1RG1LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0RE1RD_0RB1RF_0LA---_1LG1RC_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=110 d1a=11 *)
Lemma sbc7_3958_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LE1LD_0LB1LF_1RD---_1RG1LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0RE1RD_0RB1RF_1LD---_1LG1RC_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [1;1;0] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3958_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE---_1RA0LG_1LG1RC_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE---_1LA0RG_1RG1LC_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3958_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE---_1RF0LG_1RD0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE---_1LF0RG_1LD0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3958_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0LC_1LA1LG_0LG---_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0RC_1RA1RG_0RG---_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3958_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0LF_0LF0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0RF_0RF0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3958_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0LF_0RA0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0RF_0LA0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3958_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0LF_0RA0LG_1RE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0RF_0LA0RG_1LE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3958_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0LF_0RD0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0RF_0LD0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3958_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0LF_1LA0LG_0RE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0RF_1RA0RG_0LE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
