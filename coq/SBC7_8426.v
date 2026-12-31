(* SBC7_8426.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8426) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8426_00 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD0RF_1RE0LD_0LA0RB_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8426_01 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1LF_1LE1LD_1RB0LC_1LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RD1RF_1RE1RD_1LB0RC_1RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8426_02 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1LF_1LE1LD_1RB0LC_1LA0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RD1RF_1RE1RD_1LB0RC_1RA0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8426_03 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1LG_1RF1LE_1LC0LE_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RD1RG_1LF1RE_1RC0RE_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_8426_04 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1RF_0LE0LA_1RB0LC_1RG---_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_8426_05 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1RF_0LE0LA_1RB0LC_1RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_8426_06 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1RF_0LE0LA_1RB0LC_1RG---_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_8426_07 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD0LA_1LE0RB_1LA0LA_1RD0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_8426_08 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD1LA_0LC1RE_0RB0LC_0RG1RE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_8426_09 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD1LA_0LC1RE_0RB0LC_1RG1RE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8426_10 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0LE_1LC0RD_---0RF_0RB0LF_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8426_11 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0LE_1LC0RD_---0RF_0RB1RC_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_8426_12 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0LE_1LC0RD_---0RF_0RB1RC_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8426_13 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0LE_1LC1RE_---0RF_0RB0LF_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8426_14 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0LE_1LC1RE_---0RF_0RB0LF_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
