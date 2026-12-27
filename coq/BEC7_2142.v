(* BEC7_2142.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2142) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2142_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LC_1RE0RF_1RF---_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RC_1LE0LF_1LF---_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2142_01 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0RG_0RF1RE_1RD0RC_1LB0RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0LG_0LF1LE_1LD0LC_1RB0LF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2142_02 : ~halts (TM_from_str "1RB---_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RG---_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LG---_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2142_03 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_0RF1RG_1LC1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_0LF1LG_1RC1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2142_04 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1LB_1RE---_1RF1LE_1RB0RF_0LC0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2142_05 : ~halts (TM_from_str "1RB---_0LC0RE_1LE1LD_0LC0LB_1RF1LG_1RD0RF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2142_06 : ~halts (TM_from_str "1RB---_0LC0RF_0RD0LC_1LE1RB_1LC1RE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LD0RC_1RE1LB_1RC1LE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2142_07 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1RD_1RE0LG_1RC0RD_0RB0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RF1LD_1LE0RG_1LC0LD_0LB0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2142_08 : ~halts (TM_from_str "1RB---_0RC---_0LD1RC_1RE0RF_1LD1RB_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_0RD1LC_1LE0LF_1RD1LB_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2142_09 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RF_---0RF_1RG0RD_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LF_---0LF_1LG0LD_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2142_10 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RG_1LE---_1LF1RE_1LG0LF_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LG_1RE---_1RF1LE_1RG0RF_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2142_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RB_1LE1RD_0RC0LE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LB_1RE1LD_0LC0RE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2142_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RF_1RB0LE_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LF_1LB0RE_1RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2142_13 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RC_0RE0LD_0LC1RF_0RG---_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LC_0LE0RD_0RC1LF_0LG---_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2142_14 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LC_1LE1RF_1LC1RE_---0RG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RC_1RE1LF_1RC1LE_---0LG_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2142_15 : ~halts (TM_from_str "1RB---_1LC0LF_---0LD_1RE1LD_1LB0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2142_16 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LC0LB_1RF---_1RG0LF_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2142_17 : ~halts (TM_from_str "1RB---_1LC1RB_1LG0LD_1LE1LD_1RF0LE_0RF0RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2142_18 : ~halts (TM_from_str "1RB---_1RC---_1RD0RD_1LE1RD_1RB1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC---_1LD0LD_1RE1LD_1LB1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2142_19 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LC_1RF0LE_0LC1LB_---1RG_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2142_20 : ~halts (TM_from_str "1RB---_1RC0RB_0LC1LD_0LF1RE_1RB1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2142_21 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1LF_0LE0LD_1RE0RB_1RF1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD1RF_0RE0RD_1LE0LB_1LF1LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2142_22 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RE_1LB1RD_1RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0LD0LE_1RB1LD_1LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2142_23 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RD_0RE1RD_1RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LD_0LE1LD_1LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2142_24 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_---0LF_1LB0LG_0RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
