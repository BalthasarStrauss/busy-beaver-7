(* SBC7_12094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12094_00 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD1LD_1LA1LE_0RA0LC_---0RG_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD1RD_1RA1RE_0LA0RC_---0LG_1LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12094_01 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD1LD_1LA1LE_0RA0LC_---1RG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD1RD_1RA1RE_0LA0RC_---1LG_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101 d1=111 d1a=11 *)
Lemma sbc7_12094_02 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD1LD_1LA1LE_0RF0LC_0LC1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD1RD_1RA1RE_0LF0RC_0RC1LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12094_03 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LE1RD_0LF0RB_0RG1LD_1LA1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RE1LD_0RF0LB_0LG1RD_1RA1RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_12094_04 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LF0LD_1RE1LC_0RC---_1RG1RA_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_12094_05 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LF0LD_1RE1LC_0RC---_1RG1RA_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12094_06 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LF1LD_0LE0LC_0RA---_1LG0RE_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RF1RD_0RE0RC_0LA---_1RG0LE_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12094_07 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LF1LD_0LE0LC_0RA---_1LG0RE_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RF1RD_0RE0RC_0LA---_1RG0LE_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12094_08 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LG0RD_0RA1RE_0LF---_0RC0LB_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12094_09 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LE1LD_1LC0LC_1LF1RF_1RA0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RE1RD_1RC0RC_1RF1LF_1LA0RG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12094_10 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RA0RD_0LF0LE_1LD1RE_0RC0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12094_11 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LD_0LB0RE_1RF---_0RG0LA_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12094_12 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LD_0LB0RE_1RF---_0RG0LA_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12094_13 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LD_0LB0RE_1RF---_1LA0RG_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12094_14 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD1LC_0RA1LE_0LD0LC_0RG0RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
