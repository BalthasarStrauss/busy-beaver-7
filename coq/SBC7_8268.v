(* SBC7_8268.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8268) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8268_00 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE1RA_1LC0LD_0LC0RF_1RB---_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8268_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0LD_0RE0RF_0LB---_0LC0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8268_02 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0LD_0RE0RF_0LB---_0LC0RA_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8268_03 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0LD_0RE0RF_0LB---_0LC0RA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8268_04 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0LD_0RE0RF_0LB---_0LC0RA_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8268_05 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0RA_0LE1LA_1LC---_0LC0LD_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1LF0LA_0RE1RA_1RC---_0RC0RD_0LF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8268_06 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF1RA_---0LE_1LC0LB_0LC0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8268_07 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF1RA_---0LE_1LC0LE_0LC0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8268_08 : ~halts (TM_from_str "1RB1LD_1LC1LA_0RD0LD_1LE1RG_0LF0RC_0LB---_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RA_0LD0RD_1RE1LG_0RF0LC_0RB---_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8268_09 : ~halts (TM_from_str "1RB1LD_1LC1LA_0RE1RD_1LE0RC_1LF0LG_0LA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RA_0LE1LD_1RE0LC_1RF0RG_0RA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8268_10 : ~halts (TM_from_str "1RB1LD_1LC1LA_1LB0RA_1LE---_1RF0LG_1RC1RE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RA_1RB0LA_1RE---_1LF0RG_1LC1LE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8268_11 : ~halts (TM_from_str "1RB1LD_1LC1LA_1LG0RD_1RC1LE_0LF---_0LG0RC_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RA_1RG0LD_1LC1RE_0RF---_0RG0LC_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8268_12 : ~halts (TM_from_str "1RB1LD_1LC1LA_1RA0LB_---1RE_1RF0RF_1RG1LG_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_8268_13 : ~halts (TM_from_str "1RB1LD_1LC1LB_1LF0LD_0RE---_1LC1RG_1RG0LE_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RB_1RF0RD_0LE---_1RC1LG_1LG0RE_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8268_14 : ~halts (TM_from_str "1RB1LD_1LC1LC_0LF0RD_---0RE_1LC1RA_0LG0LC_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RC_0RF0LD_---0LE_1RC1LA_0RG0RC_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
