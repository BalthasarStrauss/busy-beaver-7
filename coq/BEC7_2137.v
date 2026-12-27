(* BEC7_2137.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2137) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2137_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LC_1RG0RE_0RF1RE_1LB1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RC_1LG0LE_0LF1LE_1RB1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2137_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0RB0LF_1RB1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2137_02 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0LB_1LE1RG_1RF1RE_1LC0RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LD0RB_1RE1LG_1LF1LE_1RC0LE_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2137_03 : ~halts (TM_from_str "1RB---_0RC---_0LD1RC_1RE1RF_0RF1RB_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_0RD1LC_1LE1LF_0LF1LB_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2137_04 : ~halts (TM_from_str "1RB---_0RC---_0LD1RC_1RE1RF_1LD1RB_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_0RD1LC_1LE1LF_1RD1LB_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=001 *)
Lemma bec7_2137_05 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RE_1LB1LC_0RF1RG_1RD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LE_1RB1RC_0LF1LG_1LD0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2137_06 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RD_---0RF_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LD_---0LF_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2137_07 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RD_---0RF_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LD_---0LF_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2137_08 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RD_0RF0LC_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LD_0LF0RC_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2137_09 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RD_1LD0RF_1RE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LD_1RD0LF_1LE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2137_10 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RE_0RE---_1LF0RC_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LE_0LE---_1RF0LC_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2137_11 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_1RE1RD_1LB0RD_0LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_1LE1LD_1RB0LD_0RB1RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2137_12 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_1LE1RF_---0LF_1RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2137_13 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RB_1RE---_1LF1RE_1LB0LF_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LB_1LE---_1RF1LE_1RB0RF_0LC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2137_14 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LG_0LB0RD_1RB0LF_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2137_15 : ~halts (TM_from_str "1RB---_1LB0LC_1LD---_1RE1LD_1RF0RE_1LG0RF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2137_16 : ~halts (TM_from_str "1RB---_1LC---_1LD0LB_1RE1LB_1RF0RE_0LF1LG_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_2137_17 : ~halts (TM_from_str "1RB---_1LC---_1LD1RC_0LE0LD_0RF1RG_1RE0RG_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC---_1RD1LC_0RE0RD_0LF1LG_1LE0LG_0LB0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2137_18 : ~halts (TM_from_str "1RB---_1LC---_1RD1LC_1RE0RD_1LF0RE_0LG0RF_1LG0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2137_19 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RE0LD_1RF0RG_1LB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LE0RD_1LF0LG_1RB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2137_20 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RF1RE_1LB1RE_0RG---_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LF1LE_1RB1LE_0LG---_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2137_21 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0RG_1RF1LE_1RB0RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2137_22 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1LD_0LE---_0RB1LE_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2137_23 : ~halts (TM_from_str "1RB---_1LC0LG_1RE1LD_0RE0LB_1RF1LE_0LC0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2137_24 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_1RF1LG_---0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_1LF1RG_---0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
