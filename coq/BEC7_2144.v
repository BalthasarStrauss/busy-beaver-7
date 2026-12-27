(* BEC7_2144.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2144) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2144_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RG_1RE---_1RF0RF_1LC1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1LG_1LE---_1LF0LF_1RC1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2144_01 : ~halts (TM_from_str "1RB---_0LB1LC_1RD1RG_1LF1RE_0RF---_0LC1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD1LG_1RF1LE_0LF---_0RC1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2144_02 : ~halts (TM_from_str "1RB---_0LC0LB_0RE1RD_1LB1RD_1LF0RG_0RF1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_0LE1LD_1RB1LD_1RF0LG_0LF1LC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2144_03 : ~halts (TM_from_str "1RB---_0LC0RB_1LE0LD_1LC---_1RF1LD_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2144_04 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LC0LF_1RB1LE_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2144_05 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RD_0RF0LC_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LD_0LF0RC_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2144_06 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RG_1LE1RG_1LF0LE_0RF1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1LD0LG_1RE1LG_1RF0RE_0LF1LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_2144_07 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RF_1LB0RG_0LB1RB_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LF_1RB0LG_0RB1LB_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2144_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_0LE0RD_1RC1LB_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2144_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_0LE0RD_1RC1LB_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2144_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_0LE1LG_1RC1LE_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2144_11 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LC_1LE1RB_1LC1RE_1LE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0LD0RC_1RE1LB_1RC1LE_1RE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2144_12 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RG_1LE1RD_1LB0LE_---0LD_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1LD1LG_1RE1LD_1RB0RE_---0RD_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2144_13 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RB_1LE---_1LF1RE_1LB0LF_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LB_1RE---_1RF1LE_1RB0RF_0LC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2144_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RF_1RB0LE_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LF_1LB0RE_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2144_15 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2144_16 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RC_1RB0RF_1RC---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LC_1LB0LF_1LC---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2144_17 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RC_1RB1RF_1LC---_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LC_1LB1LF_1RC---_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2144_18 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RC_1LE0RB_---1LF_1RD0LF_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LC_1RE0LB_---1RF_1LD0RF_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2144_19 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0LF_0LE1LD_1RF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_2144_20 : ~halts (TM_from_str "1RB---_1LC---_1LD0LC_1RE1LB_0RF0RE_1LF1RG_0LD0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2144_21 : ~halts (TM_from_str "1RB---_1LC---_1RF0LD_0RE1LB_0LC0RD_1RE0LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2144_22 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RF0LE_1LB1RE_1RE0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LF0RE_1RB1LE_1LE0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2144_23 : ~halts (TM_from_str "1RB---_1LC0LB_0RD0LB_0RE1RD_1RG0RF_1RE---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LD0RB_0LE1LD_1LG0LF_1LE---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2144_24 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0RG_1RF1LE_1RB0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
