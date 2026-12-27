(* BEC7_2145.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2145) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2145_00 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_1LB---_0LF0RE_0RC1LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2145_01 : ~halts (TM_from_str "1RB---_1LC0LF_0LD1LB_1RE0LD_0RE1RF_1LC0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2145_02 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1LD_1LC0LB_1RF0LE_0RF1RB_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2145_03 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0LD_1LB---_1RF1LE_1RB0RF_0LB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2145_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0RE0LB_0LC0RE_1RE1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2145_05 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_0RF1RG_1LD1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_0LF1LG_1RD1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2145_06 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RE0LF_1RB0RB_1LG0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2145_07 : ~halts (TM_from_str "1RB---_1LC1LD_0RD0LC_0LB1RE_0RF1RG_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LD0RC_0RB1LE_0LF1LG_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2145_08 : ~halts (TM_from_str "1RB---_1LC1LF_---0LD_1RE1LD_1LB1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2145_09 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1LC_1RE0LD_0RE0RF_1LB1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2145_10 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_0LB1RE_0RF---_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_0RB1LE_0LF---_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2145_11 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_---0RF_1RD0RG_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_---0LF_1LD0LG_1LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2145_12 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RB_---1RF_0RG1LF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LB_---1LF_0LG1RF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2145_13 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RG_1RB0RF_1RD---_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LG_1LB0LF_1LD---_0LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2145_14 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_1LD0RF_1RB0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_1RD0LF_1LB0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2145_15 : ~halts (TM_from_str "1RB---_1LC1RG_0RD1RC_1LE1RD_0LF0LE_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LD1LC_1RE1LD_0RF0RE_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2145_16 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0RD1RE_0RF1LC_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0LD1LE_0LF1RC_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2145_17 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1RC_1LE0RC_1RB0LF_0LE1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2145_18 : ~halts (TM_from_str "1RB---_1RC---_1LD0RD_1LE1RD_1RB0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC---_1RD0LD_1RE1LD_1LB0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2145_19 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RG_1LB0RE_1RD1RE_0LB1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LG_1RB0LE_1LD1LE_0RB1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2145_20 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RG_1RE1RD_1LB0RD_0LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LG_1LE1LD_1RB0LD_0RB1RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2145_21 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LC_0RE0RD_0LF1LC_1LE0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2145_22 : ~halts (TM_from_str "1RB---_1RC0RB_0LC1LD_0LF1LE_1RB1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2145_23 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RG_1LE0LD_0RE1RF_0RB0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LG_1RE0RD_0LE1LF_0LB0RF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2145_24 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1LE_1RC0LF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
