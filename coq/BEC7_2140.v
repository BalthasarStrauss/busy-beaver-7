(* BEC7_2140.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2140) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2140_00 : ~halts (TM_from_str "1RB---_0LC0LB_0RE0RD_1LE1RG_1RF0LB_0RG1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_0LE0LD_1RE1LG_1LF0RB_0LG1LD_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2140_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LC_---1RE_1LF0RF_0RG1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RC_---1LE_1RF0LF_0LG1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2140_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LE1LD_0LC0LB_1LF---_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_2140_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RF_1LB1LF_0LB1RB_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LF_1RB1RF_0RB1LB_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2140_04 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_1RE0LB_1LB0RD_0LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_1LE0RB_1RB0LD_0RB1RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2140_05 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_0LE0LD_1RF0RC_1RB---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_0RE0RD_1LF0LC_1LB---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2140_06 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RF_0RE---_1LF0RB_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LF_0LE---_1RF0LB_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_2140_07 : ~halts (TM_from_str "1RB---_1LC---_1LD0LC_1RE1LB_0RF0RE_1LF1RG_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2140_08 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LC_0RE0LD_1RE0RF_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LD0RC_0LE0RD_1LE0LF_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2140_09 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_1LB---_1RF0RE_0LF1LG_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2140_10 : ~halts (TM_from_str "1RB---_1LC0LF_0RC0RD_1RD1LE_1LF1RG_0LB---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LC0LD_1LD1RE_1RF1LG_0RB---_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2140_11 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1LF0RF_1RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1RF0LF_1LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2140_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_0RF1RG_1LD1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_0LF1LG_1RD1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2140_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LG1LD_1RB1LG_1RF0RE_0LF1LC_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2140_14 : ~halts (TM_from_str "1RB---_1LC1RB_---1LD_1LE0LE_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2140_15 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_---0RF_1RD0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_---0LF_1LD0LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2140_16 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0LC_1RG1RF_0RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0RC_1LG1LF_0LG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2140_17 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0RD1RE_0RF0LE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0LD1LE_0LF0RE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2140_18 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1RE_1LF0LE_1LD0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2140_19 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RF_1RE---_0LB0LE_0RG1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LF_1LE---_0RB0RE_0LG1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2140_20 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0RC_0RB1LE_0LF0LC_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2140_21 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RE_1LB1RD_0RF---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LE_1RB1LD_0LF---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2140_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_1RB---_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_1LB---_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2140_23 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LC0LF_1LE---_------") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2140_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_---1LE_------") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
