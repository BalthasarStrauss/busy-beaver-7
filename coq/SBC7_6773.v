(* SBC7_6773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6773_00 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LD1LD_1LE0LC_1RF1LB_0RA0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RD1RD_1RE0RC_1LF1RB_0LA0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6773_01 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RA0LD_1LE1LC_1RF1LF_---1RG_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6773_02 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LB1LD_1RC0LE_0LD---_1RA0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RB1RD_1LC0RE_0RD---_1LA0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6773_03 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LD1LC_1RE0LB_---0RB_0RG1LE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RD1RC_1LE0RB_---0LB_0LG1RE_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6773_04 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LD1LC_1RE0LB_---0RB_0RG1LE_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RD1RC_1LE0RB_---0LB_0LG1RE_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6773_05 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LD1LC_1RE0LB_---0RB_0RG1LE_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RD1RC_1LE0RB_---0LB_0LG1RE_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6773_06 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LD1RC_1RE0LE_0LC0RF_1RA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6773_07 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LE1LD_0RE1LE_1LF0RF_1RA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RE1RD_0LE1RE_1RF0LF_1LA0RC_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6773_08 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LF1LD_0RE0LB_0LB0RF_1RA0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RF1RD_0LE0RB_0RB0LF_1LA0RE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_6773_09 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LF1LD_0RE0LB_0LB0RF_1RA0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RF1RD_0LE0RB_0RB0LF_1LA0RE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6773_10 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LF1LD_0RE0LD_0LB0RF_1RA0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RF1RD_0LE0RD_0RB0LF_1LA0RE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_6773_11 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RA0LD_1LE0RC_0RB---_1LB0LD_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1LA0RD_1RE0LC_0LB---_1RB0RD_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6773_12 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RA0LD_1LE1LE_0RB---_1LB0LA_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1LA0RD_1RE1RE_0LB---_1RB0RA_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_6773_13 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RA0LD_1LE1LF_0RD---_1LB0LA_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1LA0RD_1RE1RF_0LD---_1RB0RA_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6773_14 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RA1LD_1RE0RC_---0LB_1LB0LD_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1LA1RD_1LE0LC_---0RB_1RB0RD_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
