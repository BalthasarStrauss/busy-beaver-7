(* SBC7_5246.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5246) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5246_00 : ~halts (TM_from_str "1RB0RC_1LC0LD_1LD0RD_0LE0RE_1RF1LG_0RC1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RD_1RD0LD_0RE0LE_1LF1RG_0LC1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5246_01 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RE1LA_0LC1LB_0RF0RA_0RG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LE1RA_0RC1RB_0LF0LA_0LG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5246_02 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RE1LA_0LC1LB_0RF0RA_1RG---_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LE1RA_0RC1RB_0LF0LA_1LG---_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=001100 d1a=- *)
Lemma sbc7_5246_03 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RE1LA_1LD0LE_0LB0RF_0RG0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LE1RA_1RD0RE_0RB0LF_0LG0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [0;0;1;1;0;0] [0;0;1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_5246_04 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RF1LA_1LB1LE_0LB---_1LB0RG_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LF1RA_1RB1RE_0RB---_1RB0LG_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_5246_05 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RF1LA_1LB1LE_0LB---_1LB0RG_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LF1RA_1RB1RE_0RB---_1RB0LG_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5246_06 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RF1RB_---0LE_1LB1RG_1RG0RA_1LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5246_07 : ~halts (TM_from_str "1RB0RC_1LC0LE_0LE0RD_0RG1LA_1RD0RF_0LB---_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5246_08 : ~halts (TM_from_str "1RB0RC_1LC0LE_0LE0RD_0RG1LA_1RD0RF_0LB---_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5246_09 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RG0LD_0RA0RG_1LA1LF_0LB---_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5246_10 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LE0RD_1LF0RE_1LF1RG_1RA0RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1RE0LD_1RF0LE_1RF1LG_1LA0LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5246_11 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LE1RD_0RC1LA_0LF1RG_1RD1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1RE1LD_0LC1RA_0RF1LG_1LD1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5246_12 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LE1RD_0RC1LA_1LF1RG_1RA0RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1RE1LD_0LC1RA_1RF1LG_1LA0LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5246_13 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB0LG_0LC1RF_0RA---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB0RG_0RC1LF_0LA---_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5246_14 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB0LG_0LC1RF_1LE0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB0RG_0RC1LF_1RE0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
