(* SBC7_2295.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2295) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0000 d1a=001 *)
Lemma sbc7_2295_00 : ~halts (TM_from_str "1RB0LC_1LC1LG_1LD0LC_1RE0LB_---0RF_1RG0RD_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_1RD0RC_1LE0RB_---0LF_1LG0LD_0LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;0;0;0] [1;0;1;0] [0;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_2295_01 : ~halts (TM_from_str "1RB0LC_1LC1LG_1LE0RD_1RF1LC_1RF1LG_---0RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_1RE0LD_1LF1RC_1LF1RG_---0LG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2295_02 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LD1LC_1RE0RF_1RF---_0RB1RG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_2295_03 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RA1LD_0LE1LC_1LF0RF_1RE0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1LA1RD_0RE1RC_1RF0LF_1LE0RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_2295_04 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RA1LD_0LE1LC_1LF0RF_1RE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1LA1RD_0RE1RC_1RF0LF_1LE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2295_05 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE0LF_1RE0RF_0RG0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE0RF_1LE0LF_0LG0RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2295_06 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE0LF_1RF0RA_0RG0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE0RF_1LF0LA_0LG0LF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2295_07 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE0LG_1RF0RA_0RC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE0RG_1LF0LA_0LC0LG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2295_08 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE0RE_0RF0LF_0RC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE0LE_0LF0RF_0LC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2295_09 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE0RF_1LF1LC_0RG---_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE0LF_1RF1RC_0LG---_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2295_10 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE0RF_1LF1LC_0RG---_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE0LF_1RF1RC_0LG---_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2295_11 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE0RF_1RD0LG_0RA0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE0LF_1LD0RG_0LA0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2295_12 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE0RF_1RD0LG_0RB0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE0LF_1LD0RG_0LB0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2295_13 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE0RF_1RD0LG_0RG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE0LF_1LD0RG_0LG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2295_14 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE1LG_1RF0RA_0RC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1RE1RG_1LF0LA_0LC0LG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
