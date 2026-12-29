(* SBC7_182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_182_00 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_0LE1LB_0RF0LB_1LB0RG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_0RE1RB_0LF0RB_1RB0LG_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_182_01 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_0LE1LG_0RF0LB_1LB0RG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_0RE1RG_0LF0RB_1RB0LG_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_182_02 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_0LE1LG_0RF0LB_1LB0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_0RE1RG_0LF0RB_1RB0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_182_03 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_1LB0RF_0RD---_0LC1RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_1RB0LF_0LD---_0RC1LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_182_04 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0LD_0LE0RD_0RC1LA_1LE1RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LF0RD_0RE0LD_0LC1RA_1RE1LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_182_05 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0LD_1LE0RC_1LC0LB_1LC0RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LF0RD_1RE0LC_1RC0RB_1RC0LG_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_182_06 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0LD_1LE0RG_1LC0LB_1LC0RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LF0RD_1RE0LG_1RC0RB_1RC0LG_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_182_07 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_182_08 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RF_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_182_09 : ~halts (TM_from_str "1RB---_0LC0LG_1RF1LD_1LE1LA_0LC0RB_0RD1RG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LF1RD_1RE1RA_0RC0LB_0LD1LG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_182_10 : ~halts (TM_from_str "1RB---_0LC0LG_1RF1LD_1LE1LA_0LC0RF_0RD0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LF1RD_1RE1RA_0RC0LF_0LD0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_182_11 : ~halts (TM_from_str "1RB---_0LC0LG_1RF1RD_1LE0RG_0RE0LB_1RD0RA_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_182_12 : ~halts (TM_from_str "1RB---_0LC0LG_1RG1RD_1RE0RA_1LF0RC_1LB0LF_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LG1LD_1LE0LA_1RF0LC_1RB0RF_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_182_13 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE0LB_1LC1RF_1RD0LG_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_182_14 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE0LB_1LC1RF_1RD0LG_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
