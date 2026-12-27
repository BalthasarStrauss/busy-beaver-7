(* BEC7_2127.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2127) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2127_00 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LC0LF_1RB1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2127_01 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RE_1LB1RD_1LC0RF_1RD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LE_1RB1LD_1RC0LF_1LD0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2127_02 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0LE_1LB1RD_0RF1RE_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0RE_1RB1LD_0LF1LE_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2127_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RE_1LB0RG_0LB1RF_1RC---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LE_1RB0LG_0RB1LF_1LC---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2127_04 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RE0LD_1RF0RG_1LB1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LE0RD_1LF0LG_1RB1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2127_05 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RE1LB_1RG0RF_1RE---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2127_06 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1RD_1LB1RD_0RF1RC_1LB1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LE1LD_1RB1LD_0LF1LC_1RB1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2127_07 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RE_1RF0LE_0RF0RA_------") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2127_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_1LB---_0LE1LF_0LB1RG_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2127_09 : ~halts (TM_from_str "1RB---_1LC0LF_0LF1LD_0LE---_0RB1LE_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2127_10 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_1RF1RG_---0RG_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_1LF1LG_---0LG_1RD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=001 *)
Lemma bec7_2127_11 : ~halts (TM_from_str "1RB---_1LC0RB_0RC1RD_0LD1LE_0LG1LF_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2127_12 : ~halts (TM_from_str "1RB---_1LC0RG_0LC0LD_1RE1RB_1RF---_0LG1RD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC0RD_1LE1LB_1LF---_0RG1LD_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2127_13 : ~halts (TM_from_str "1RB---_1LC1RB_---1LD_1RE0LE_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2127_14 : ~halts (TM_from_str "1RB---_1LC1RB_1LG0LD_0LE1LD_1RF1LE_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2127_15 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RG_1LB1LE_1LB1LF_0LB---_0RC1RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2127_16 : ~halts (TM_from_str "1RB---_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_2127_17 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0LE_1LF1LC_0LD0RF_1RB1LG_1LD---") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2127_18 : ~halts (TM_from_str "1RB---_1RC0RB_1RD1RB_0LE0LF_---0LF_1LG1LD_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2127_19 : ~halts (TM_from_str "1RB---_1RC0RD_1LD---_1RE1RD_1LF0RE_0LF0LG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD---_1LE1LD_1RF0LE_0RF0RG_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2127_20 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2127_21 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1RD0LF_0LG1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2127_22 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RF_0LE1LB_0LB---_0RG0RF_0LC0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2127_23 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1LC_1LB0LE_1RF1LE_1RD0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2127_24 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RC_1LE0LF_1RA1LF_1LD---_------") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.
