(* SBC7_4525.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4525) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4525_00 : ~halts (TM_from_str "1RB0LG_1RC0LG_0RD0LF_1RE1LD_1LC0RC_1LA---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RG_0LD0RF_1LE1RD_1RC0LC_1RA---_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1000 d1=1100 d1a=11 *)
Lemma sbc7_4525_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LC1RD_1LE1RA_0RG1LF_---0LA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0RC1LD_1RE1LA_0LG1RF_---0RA_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_4525_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RB_1LF1RE_1LE0LC_0LA0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;0;1;0;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_4525_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RD_0LB1RE_1LF---_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LD_0RB1LE_1RF---_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4525_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RC_1LD1RE_---1LF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LC_1RD1LE_---1RF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4525_05 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RC_1LE---_1LE1LF_0RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LC_1RE---_1RE1RF_0LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4525_06 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RC_1LE---_1LE1LF_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LC_1RE---_1RE1RF_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4525_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RC_1LE---_1LF---_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LC_1RE---_1RF---_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_4525_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RC_1RE---_1LF0LA_0RG1LE_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LC_1LE---_1RF0RA_0LG1RE_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4525_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0LE_1RF0LE_1LC1LC_1RG0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4525_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0LE_1RF1RE_1LC1LC_1RG0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4525_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0LE_1RF1RE_1RE1LC_1RG0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4525_12 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0LF0LE_0RG0LF_1RA1LE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_4525_13 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0RE0LE_0LC0LF_1RA1LE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4525_14 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_1RF0LE_0RG0LF_1RA1LE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
