(* SBC7_6030.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6030) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6030_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE1LC_0LA0RB_0RG0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6030_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE1LC_0LA0RB_0RG0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6030_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE1LC_0LA0RB_0RG0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6030_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE1LC_0LA0RB_1RG0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6030_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE1LC_0LA0RB_1RG0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6030_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE1LC_0LA0RB_1RG0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6030_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE1LC_0LG0RB_1RG0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6030_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LC_1RA0LB_---1RF_1LF0RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RC_1LA0RB_---1LF_1RF0LG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6030_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LC_1RA0LB_---1RF_1LF0RG_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RC_1LA0RB_---1LF_1RF0LG_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6030_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LC_1RA0LB_---1RF_1LF0RG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RC_1LA0RB_---1LF_1RF0LG_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_6030_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1LD_0RA0LE_1RA0LC_0RG1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE1RD_0LA0RE_1LA0RC_0LG1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6030_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1LD_0RA0LE_1RA0LC_0RG1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE1RD_0LA0RE_1LA0RC_0LG1LF_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_6030_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1LD_0RA0LE_1RA0LC_1LC0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE1RD_0LA0RE_1LA0RC_1RC0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_6030_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1LD_0RA0LE_1RA0LC_1LC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE1RD_0LA0RE_1LA0RC_1RC1LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_6030_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1LD_1RA0LE_1RA0LC_0RG1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE1RD_1LA0RE_1LA0RC_0LG1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.
