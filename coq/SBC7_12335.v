(* SBC7_12335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_12335_00 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RD0RD_1LB1RE_1LF0RA_0LD0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_0LD0LD_1RB1LE_1RF0LA_0RD0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_12335_01 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RD0RD_1LB1RE_1LF0RA_0LD0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_0LD0LD_1RB1LE_1RF0LA_0RD0RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12335_02 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RG0LD_1RE0LA_1RB0RF_1RC---_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12335_03 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RG1RD_1RA1RE_1LF0RB_1LD0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12335_04 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD1RC_1LF0LE_---1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12335_05 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD1RC_1RF0LE_---1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12335_06 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LE0LD_0RC---_1LF0RF_1RG1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1RE0RD_0LC---_1RF0LF_1LG1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12335_07 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RA0LD_1RA1LF_0LD0RC_0LA1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1LA0RD_1LA1RF_0RD0LC_0RA1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12335_08 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RB0LD_1LB1LF_0LC1RF_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1LB0RD_1RB1RF_0RC1LF_0LA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12335_09 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RB0LD_1LB1LF_0LC1RF_1LA---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1LB0RD_1RB1RF_0RC1LF_1RA---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12335_10 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF1LD_0LE1LF_1LC1RB_0RA0RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12335_11 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF1LD_0LE1LF_1LC1RE_0RA0RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12335_12 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF1LD_0LE1RG_1LC1RB_0RA0RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12335_13 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF1LD_0LE1RG_1LC1RE_0RA0RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12335_14 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF1LD_1LE0LB_0RD1RE_1RA0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
