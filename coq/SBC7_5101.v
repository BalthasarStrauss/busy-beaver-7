(* SBC7_5101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5101_00 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1RB_0RE0LF_1LF0RC_0LB0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1LB_0LE0RF_1RF0LC_0RB0RE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5101_01 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1RB_1LE0RA_1LF0LE_1LB1RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1LB_1RE0LA_1RF0RE_1RB1LE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5101_02 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1RB_1LE0RA_1RG0LF_0LE1LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1LB_1RE0LA_1LG0RF_0RE1RB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5101_03 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1RG_1LE1LC_1LB0LF_0LE---_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1LG_1RE1RC_1RB0RF_0RE---_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_5101_04 : ~halts (TM_from_str "1RB0RC_0LA0RA_0RD0RG_1RE1LF_1LD0LG_1LG---_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_0LD0LG_1LE1RF_1RD0RG_1RG---_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_5101_05 : ~halts (TM_from_str "1RB0RC_0LA0RA_0RD1RB_1RE1LF_1LD0LG_1LG---_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_0LD1LB_1LE1RF_1RD0RG_1RG---_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_5101_06 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD0RD_1LE0LG_0LF0LD_0RA1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD0LD_1RE0RG_0RF0RD_0LA1RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_5101_07 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD0RD_1LE1LA_0LF0LD_0RA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD0LD_1RE1RA_0RF0RD_0LA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5101_08 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD0RD_1LE1LA_1LF0LD_0RC1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD0LD_1RE1RA_1RF0RD_0LC1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_5101_09 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD0RD_1LE1LA_1LF0LD_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD0LD_1RE1RA_1RF0RD_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5101_10 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD0RD_1LE1LA_1LF0LD_1RD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD0LD_1RE1RA_1RF0RD_1LD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_5101_11 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD0RD_1LE1LG_0LF0LD_0RA1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD0LD_1RE1RG_0RF0RD_0LA1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_5101_12 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD0RD_1LE1LG_0LF0LD_0RG1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD0LD_1RE1RG_0RF0RD_0LG1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5101_13 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD0RD_1LE1LG_1LF0LD_0RC1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD0LD_1RE1RG_1RF0RD_0LC1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5101_14 : ~halts (TM_from_str "1RB0RC_0LA0RA_1RD0RC_1LE1RA_1LF0LE_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1LD0LC_1RE1LA_1RF0RE_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
