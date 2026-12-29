(* SBC7_1076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_1076_00 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RG_0RF1LE_1LC0LD_1RE0LG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_1076_01 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RG_0RF1LE_1LC0LD_1RE1RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1076_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RG_1LF0LE_1LD0RC_1LA1LF_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1076_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RG_1RF0LE_1LD0RC_1LA1LF_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1076_04 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0LF1LE_0RG0LD_1LA0RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0RF1RE_0LG0RD_1RA0LA_0RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1076_05 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0LF1LE_1LD0LD_1LA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0RF1RE_1RD0RD_1RA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1076_06 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0LF1LE_1LD0LD_1LA0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0RF1RE_1RD0RD_1RA0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1076_07 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0LF1LE_1LD0LD_1LA0RA_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0RF1RE_1RD0RD_1RA0LA_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1076_08 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0LF1LE_1LD0LD_1LG0RA_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0RF1RE_1RD0RD_1RG0LA_1LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1076_09 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LB_1RE0LF_1LD0RA_1LD0LF_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_1076_10 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LE_1LC0RF_1LD0LC_1LA0RC_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RE_1RC0LF_1RD0RC_1RA0LC_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_1076_11 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LE_1LC0RF_1LF0LC_1LA0RD_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RE_1RC0LF_1RF0RC_1RA0LD_1LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_1076_12 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LE_1LC0RF_1LF0LC_1LA0RF_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RE_1RC0LF_1RF0RC_1RA0LF_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_1076_13 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LE_1LC0RF_1LF0LC_1LA0RF_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RE_1RC0LF_1RF0RC_1RA0LF_1LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1076_14 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_0RE1LD_1LB1LA_0LA1LC_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
