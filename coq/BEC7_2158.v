(* BEC7_2158.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2158) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2158_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF0LB_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF0RB_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2158_01 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0RD_1RE0LD_0RB1RE_---1RG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2158_02 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LB_1RE1LD_0LC0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2158_03 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RB_1LE1RB_0RF0LE_0LD1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LB_1RE1LB_0LF0RE_0RD1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2158_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD---_0RE1RD_1LF1RE_0LG0LF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD---_0LE1LD_1RF1LE_0RG0RF_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2158_05 : ~halts (TM_from_str "1RB---_1RC0RF_0LC0LD_1LD1RE_1RF1LG_0RB---_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2158_06 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LC_1LE1RB_1LC1RE_1LE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0LD0RC_1RE1LB_1RC1LE_1RE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2158_07 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RE_1LB1RD_0LB---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0LD1LE_1RB1LD_0RB---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2158_08 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RE_1LB1RD_1LF---_0LB0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LE_1RB1LD_1RF---_0RB0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2158_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE1RD_0RC0LE_0LD0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RE1LD_0LC0RE_0RD0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2158_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE1RD_0RC0LE_1LE0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RE1LD_0LC0RE_1RE0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2158_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0RB_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2158_12 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1LE_0RB0LF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2158_13 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RE_0LE---_0RF1RE_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LE_0RE---_0LF1LE_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2158_14 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RE_0LE---_1RF1RE_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LE_0RE---_1LF1LE_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2158_15 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_---0LF_1LB0LG_1LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2158_16 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0RC_0RB1LE_0LF0RE_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2158_17 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0RC_0RB1LE_0LF1RC_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2158_18 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LC_---1RG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RC_---1LG_0RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2158_19 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RF_1RF0LE_0LG1LC_1RC1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LF_1LF0RE_0RG1RC_1LC1LB_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2158_20 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RF0LE_0LD1LC_---1RB_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LG_1LF0RE_0RD1RC_---1LB_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2158_21 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LG1LC_1RC1RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RG1RC_1LC1LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2158_22 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RB_1LE1RB_0RF0LE_0LD1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1LD0LB_1RE1LB_0LF0RE_0RD1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2158_23 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_1RF0LE_0LD1LC_1RC1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_1LF0RE_0RD1RC_1LC1LB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2158_24 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RC_1LE0RC_1RB0LF_0LE1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
