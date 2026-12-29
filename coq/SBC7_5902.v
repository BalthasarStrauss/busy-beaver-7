(* SBC7_5902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5902_00 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD1LC_1RA0LG_0RF0LE_1RA---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD1RC_1LA0RG_0LF0RE_1LA---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5902_01 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD1LC_1RA0LG_0RF1RA_1RA---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD1RC_1LA0RG_0LF1LA_1LA---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5902_02 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD1LC_1RA0LG_1RF1RA_1LA---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD1RC_1LA0RG_1LF1LA_1RA---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5902_03 : ~halts (TM_from_str "1RB0RE_1LC0LB_---1RD_0LA1LE_1LF1RA_1LG0RA_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5902_04 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LD0RB_1RE1RB_0RF1LG_1LC1RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5902_05 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LF1RD_1LB0RE_1LC0RA_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_0RF1LD_1RB0LE_1RC0LA_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5902_06 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LF1RD_1LB0RE_1LC0RA_1RE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_0RF1LD_1RB0LE_1RC0LA_1LE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5902_07 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD0LB_1RA0LB_0RD0RF_1RE0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_5902_08 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LE0RD_0LB0RD_1RF1LG_1RA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1RE0LD_0RB0LD_1LF1RG_1LA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_5902_09 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_0RE1RB_0RG1RD_1RG---_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_5902_10 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_1RA0RD_1RF1LD_0RC0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5902_11 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_1RE0RD_0LA0RF_1RG---_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110010 d1a=- *)
Lemma sbc7_5902_12 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LB_0RE0LA_1RF0RG_1RA0RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110010 d1a=- *)
Lemma sbc7_5902_13 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LB_0RE0LA_1RF1RG_1RA0RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110010 d1a=- *)
Lemma sbc7_5902_14 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LB_0RE0LG_1RF0RB_1RA0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.
