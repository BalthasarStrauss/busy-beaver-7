(* SBC7_5030.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5030) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5030_00 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE1RB_1RA0LF_1LE1LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5030_01 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD1LG_1LE0RB_1RF0LE_1LA0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5030_02 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD---_1LA0RE_1RG1LF_1RD1LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5030_03 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD0LA_1LE1LB_0LF1RG_1RC1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD0RA_1RE1RB_0RF1LG_1LC1RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5030_04 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD0LA_1LE1LF_0LF1RG_1RC1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD0RA_1RE1RF_0RF1LG_1LC1RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5030_05 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD0LA_1LE1RC_0LF1RG_1RC1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD0RA_1RE1LC_0RF1LG_1LC1RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5030_06 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD0RE_0LE---_1LF1RG_1LB0LF_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD0LE_0RE---_1RF1LG_1RB0RF_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5030_07 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD0RE_0LE---_1LF1RG_1LB0LF_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD0LE_0RE---_1RF1LG_1RB0RF_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5030_08 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD0RE_0LE---_1LF1RG_1LB0LF_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD0LE_0RE---_1RF1LG_1RB0RF_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5030_09 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RE_1LB0LD_1LD1LF_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LE_1RB0RD_1RD1RF_0LG---_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5030_10 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RE_1LB0LD_1LD1RF_0LA0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LE_1RB0RD_1RD1LF_0RA0LG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5030_11 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RE_1LB0LD_1LD1RF_0LA0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LE_1RB0RD_1RD1LF_0RA0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5030_12 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RE_1LB0LD_1LD1RF_0LA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LE_1RB0RD_1RD1LF_0RA1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5030_13 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RE_1LB0LD_1LD1RF_0LF1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LE_1RB0RD_1RD1LF_0RF1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5030_14 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0RE_1LA---_1LF1RG_1LB0LF_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD0LE_1RA---_1RF1LG_1RB0RF_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
