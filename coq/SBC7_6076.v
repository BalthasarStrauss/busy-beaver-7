(* SBC7_6076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6076_00 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0LF_---1RA_0RF1RE_1LG0LB_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0RF_---1LA_0LF1LE_1RG0RB_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6076_01 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RA_1LE0LD_0LA0LF_---0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LA_1RE0RD_0RA0RF_---0RG_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6076_02 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RA_1LE0LD_0LA0LF_---0LG_1RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LA_1RE0RD_0RA0RF_---0RG_1LC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6076_03 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6076_04 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6076_05 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6076_06 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6076_07 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RA_1LE0LD_0LF0LG_1RB1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LA_1RE0RD_0RF0RG_1LB1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6076_08 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RF_1RG0LE_0RG1RA_---0LC_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6076_09 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD1RE_1LA0LD_0RF0LC_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6076_10 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1LE_1LF0RC_0RF---_1RG0LD_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6076_11 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1RF_1RE1LC_---1RF_0RC1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6076_12 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1RF_1RE1LC_---1RF_0RC1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6076_13 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1RF_1RE1LC_---1RF_0RC1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6076_14 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1RF_1RE1LC_---1RF_0RC1RG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.
