(* BEC7_2129.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2129) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2129_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RG_0RE1RF_1LC1RE_1RE---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1LG_0LE1LF_1RC1LE_1LE---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2129_01 : ~halts (TM_from_str "1RB---_0LB1LC_1RC1RD_0RE0RG_0RF1RE_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LC1LD_0LE0LG_0LF1LE_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2129_02 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0RG_0RE1RC_0RF---_1LB0RF_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0LG_0LE1LC_0LF---_1RB0LF_1LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2129_03 : ~halts (TM_from_str "1RB---_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RG---_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LG---_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2129_04 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_0RF1RG_1LC1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_0LF1LG_1RC1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2129_05 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LB_1RE1LD_0LC0RE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2129_06 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LB0LF_1RB1LE_1RE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2129_07 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RE_1LB1RG_1LC0RF_1RD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LE_1RB1LG_1RC0LF_1LD0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2129_08 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RC_0RE0LD_0LC1RF_0RG---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD1LC_0LE0RD_0RC1LF_0LG---_1RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2129_09 : ~halts (TM_from_str "1RB---_0RC1LB_1RD1RF_0RE---_1LF0RB_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1LD1LF_0LE---_1RF0LB_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2129_10 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LC_0LB0RD_1RB0LF_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2129_11 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LG_0LB0RD_0LF---_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2129_12 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0LF_1RE0LG_0RE0RB_1RE1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2129_13 : ~halts (TM_from_str "1RB---_1LC0LB_0RD0LB_0RE1RD_1RG0RF_1RE---_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LD0RB_0LE1LD_1LG0LF_1LE---_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2129_14 : ~halts (TM_from_str "1RB---_1LC0LB_0RF1RD_---1LE_1LB1RE_0RG1RC_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LF1LD_---1RE_1RB1LE_0LG1LC_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2129_15 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LC_0RE1RE_1RE0RF_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LD0RC_0LE1LE_1LE0LF_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2129_16 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_1LB1RD_---1RF_0RG1RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LE0LD_1RB1LD_---1LF_0LG1LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2129_17 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_1LB1RD_0LC1RF_0RG1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LE0LD_1RB1LD_0RC1LF_0LG1LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2129_18 : ~halts (TM_from_str "1RB---_1LC0LD_0RB1LB_1RE0LG_1RF1LE_0LC0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_2129_19 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0RF_1RF---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2129_20 : ~halts (TM_from_str "1RB---_1LC0LG_1LE1LD_0LB---_1RF1LE_1RB0RF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2129_21 : ~halts (TM_from_str "1RB---_1LC0RF_0LC0LD_1RE1RB_1RD1RG_0RB1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RC0RD_1LE1LB_1LD1LG_0LB1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2129_22 : ~halts (TM_from_str "1RB---_1LC0RG_0LC0LD_1RE1RB_1RF---_0RB1RD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC0RD_1LE1LB_1LF---_0LB1LD_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2129_23 : ~halts (TM_from_str "1RB---_1LC1LF_1LE1LD_0LE---_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2129_24 : ~halts (TM_from_str "1RB---_1LC1LF_1RE1LD_0LE---_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
