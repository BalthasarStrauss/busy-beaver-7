(* SBC7_4378.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4378) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4378_00 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD1LC_1LE0RE_0RC0LF_1LA---_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD1RC_1RE0LE_0LC0RF_1RA---_0RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4378_01 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD1RB_0RE---_1LF0LB_0LB1RD_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD1LB_0LE---_1RF0RB_0RB1LD_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4378_02 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD1RB_0RE---_1LF1RD_0LB1RD_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD1LB_0LE---_1RF1LD_0RB1LD_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_4378_03 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD0LA_1LD0LE_0LF0RA_1LA0LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD0RA_1RD0RE_0RF0LA_1RA0RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_4378_04 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD0LA_1LD0LE_0LF0RA_1LA0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD0RA_1RD0RE_0RF0LA_1RA0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4378_05 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD1RG_0RE---_1LF1RA_0LA0RB_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4378_06 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD1RG_0RE---_1LF1RA_0LA0RC_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_4378_07 : ~halts (TM_from_str "1RB0LG_0RC1LC_0LD0RF_1LE0RB_1RC0LA_1RA0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4378_08 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD1RF_0LE0RA_1LF1LA_1RB0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD1LF_0RE0LA_1RF1RA_1LB0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4378_09 : ~halts (TM_from_str "1RB0LG_0RC1LD_0LD1RA_0RE0RB_1LF1RC_0LA---_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4378_10 : ~halts (TM_from_str "1RB0LG_0RC1LD_0LD1RA_0RE0RF_1LF---_0LA0RB_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4378_11 : ~halts (TM_from_str "1RB0LG_0RC1LD_0LD1RA_0RE0RF_1LF---_0LA0RB_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4378_12 : ~halts (TM_from_str "1RB0LG_0RC1LD_0LD1RA_0RE0RF_1LF---_0LA0RB_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4378_13 : ~halts (TM_from_str "1RB0LG_0RC1LD_0LD1RA_0RE0RF_1LF---_0LA0RB_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4378_14 : ~halts (TM_from_str "1RB0LG_0RC1LD_0LD1RA_0RE0RF_1LF---_0LA0RB_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
