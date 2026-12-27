(* BEC7_2135.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2135) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2135_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LC_1RG0RE_0RF1RE_1LB1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RC_1LG0LE_0LF1LE_1RB1LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2135_01 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_1LB0RG_0LB0RG_---1RB_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_1RB0LG_0RB0LG_---1LB_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_2135_02 : ~halts (TM_from_str "1RB---_0RC0RB_1LC0LD_1LE1LF_1RB1LD_0LG0RF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2135_03 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_0RE1RF_0RF---_1LC1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RG_0LE1LF_0LF---_1RC1LE_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2135_04 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RC_0RE0LD_0LC1RF_0RG---_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD1LC_0LE0RD_0RC1LF_0LG---_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2135_05 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RB_0LB0RD_0LF1LG_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2135_06 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RC_1RB1RF_1RC---_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LC_1LB1LF_1LC---_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2135_07 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RC_1LE0RB_---1LF_1RD0LF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LC_1RE0LB_---1RF_1LD0RF_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2135_08 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_1LB1RD_---1RF_0RG1LG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LE0LD_1RB1LD_---1LF_0LG1RG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2135_09 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RE_1RF0LE_0RF0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2135_10 : ~halts (TM_from_str "1RB---_1LC1LG_1LF0LD_0RD0RE_1LB1RE_1RD0LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2135_11 : ~halts (TM_from_str "1RB---_1LC1RB_---1LD_1RE0LE_0LF1LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_2135_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RD1LE_0RB0RB_1RG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LD1RE_0LB0LB_1LG---_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2135_13 : ~halts (TM_from_str "1RB---_1LC1RG_0RD0LC_0LB1RE_1LD0RF_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LD0RC_0RB1LE_1RD0LF_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2135_14 : ~halts (TM_from_str "1RB---_1RC---_1LD0RC_0LD0LE_1RF1RC_0RG1RB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC---_1RD0LC_0RD0RE_1LF1LC_0LG1LB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2135_15 : ~halts (TM_from_str "1RB---_1RC---_1LD1RC_1LE0LD_1RF0LE_0RG1RG_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC---_1RD1LC_1RE0RD_1LF0RE_0LG1LG_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2135_16 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1LF0LE_---1LC_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2135_17 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1RB1LE_---1LC_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2135_18 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1RE1RD_1LB0RD_0LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LG_1LE1LD_1RB0LD_0RB1RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2135_19 : ~halts (TM_from_str "1RB---_1RC0RB_0LC1LD_0LG1LE_1RF1LG_1LD0RB_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2135_20 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RB_0RG0LE_0LD1RF_1RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LB_0LG0RE_0RD1LF_1LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2135_21 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1LE_0RC0LF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2135_22 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1LF0LG_---1LG_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2135_23 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LF_0LB1LE_---0LF_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2135_24 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_0RG0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.
