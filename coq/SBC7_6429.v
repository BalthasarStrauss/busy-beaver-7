(* SBC7_6429.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6429) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_6429_00 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD1RA_1RE0LE_0LC1LE_1RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_6429_01 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD1RC_1RA0LE_1RF1LF_0RD0LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6429_02 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD1RE_1RG1LC_---1RF_1LD0LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6429_03 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1LE1LB_0LF1RG_1RC1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1RE1RB_0RF1LG_1LC1RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6429_04 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1LE1LF_0LF1RG_1RC1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1RE1RF_0RF1LG_1LC1RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6429_05 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1LE1RC_0LF1RG_1RC1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1RE1LC_0RF1LG_1LC1RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6429_06 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LF_1LA---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6429_07 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0RB_1LA---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6429_08 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0RD_1LA---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6429_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0RF_1LA---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6429_10 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1LA_1LA---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6429_11 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1LB_1LA---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6429_12 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1LF_1LA---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6429_13 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1RB_1LA---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6429_14 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1RD_1LA---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
