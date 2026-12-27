(* BEC7_2131.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2131) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2131_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LC_1RE0RF_1LF---_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RC_1LE0LF_1RF---_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2131_01 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RG_1RE---_1LF0RF_1LC1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1LG_1LE---_1RF0LF_1RC1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2131_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1LB_1LE---_1RF1LE_1RB0RF_0LC0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2131_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LE1LD_0LC0LB_1RF---_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2131_04 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1RD_1RE1RF_1RC0RD_0RB0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RF1LD_1LE1LF_1LC0LD_0LB0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2131_05 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RE_1LB1RD_0RF---_1RD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LE_1RB1LD_0LF---_1LD0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2131_06 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RD_---0RF_1RG0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LD_---0LF_1LG0LG_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2131_07 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RD_1RC0RF_1RE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LD_1LC0LF_1LE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_2131_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LC0LD_1LE1LF_1RB1LD_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2131_09 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_1LE1LF_---0LF_1RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2131_10 : ~halts (TM_from_str "1RB---_0RC0RF_1LC0LD_1LE1LF_1RF1LD_0LG0RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2131_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RC_0LE0LD_1RA0RC_1LE1RF_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LC_0RE0RD_1LA0LC_1RE1LF_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2131_12 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RC_1RB0RF_1LC---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LC_1LB0LF_1RC---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2131_13 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RF_1LE1RD_0RC0LE_---0RG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LF_1RE1LD_0LC0RE_---0LG_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2131_14 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RE1LB_1RG0RF_1RE---_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2131_15 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_1LB1RD_---1RF_0RG1LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LE0LD_1RB1LD_---1LF_0LG1RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2131_16 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0RG_1RF1LE_1RB0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2131_17 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_1LB---_1RF0RE_0LG0RE_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2131_18 : ~halts (TM_from_str "1RB---_1LC0LF_0LD1LB_1RE0LG_0RE1RB_1LC0RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2131_19 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1RD_0RC1LE_0LB1LF_1LB---_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2131_20 : ~halts (TM_from_str "1RB---_1LC1LF_1LF1LD_0LE---_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2131_21 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0RE1RB_1LF0RG_0RF1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0LE1LB_1RF0LG_0LF1LD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2131_22 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF1LC_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF1RC_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2131_23 : ~halts (TM_from_str "1RB---_1RC---_1LD1RC_1LE0LD_1RF0LE_0RG0LF_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC---_1RD1LC_1RE0RD_1LF0RE_0LG0RF_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2131_24 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1RC_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
