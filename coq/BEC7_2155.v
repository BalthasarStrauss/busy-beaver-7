(* BEC7_2155.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2155) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2155_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LC_---1RE_1RF0RF_0RG1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RC_---1LE_1LF0LF_0LG1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2155_01 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RF_---0RF_1RG0RD_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LF_---0LF_1LG0LD_1LD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2155_02 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RF_1LE1RG_1LF0LE_0RC0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LF_1RE1LG_1RF0RE_0LC0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2155_03 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0LF_1LE0RB_0LG1LF_1RD1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2155_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2155_05 : ~halts (TM_from_str "1RB---_0RC1RD_1RD1RE_0RE---_1LF0RC_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1LD1LE_0LE---_1RF0LC_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2155_06 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LC_0RD0RE_1LB1LF_0LG---_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2155_07 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RE1LB_1RG0RF_1RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_2155_08 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1RD_1LB1RD_0RF1RC_0RG1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LE1LD_1RB1LD_0LF1LC_0LG1LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2155_09 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0RG_1RF1LE_1RB0RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2155_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0RE0LD_1LC1RF_---0RB_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0LE0RD_1RC1LF_---0LB_1LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2155_11 : ~halts (TM_from_str "1RB---_1LC1LG_0LD1LC_1RE1LD_0RF0RE_1LB1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2155_12 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2155_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LB1RF_1LE1RD_1LB0LE_0RG---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RB1LF_1RE1LD_1RB0RE_0LG---_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2155_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD0LE_1RF1RC_1RB---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD0RE_1LF1LC_1LB---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2155_15 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LF_0LB1LE_---1LF_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2155_16 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RE_1LB---_1RF1RE_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LE_1RB---_1LF1LE_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2155_17 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1LF_1LE0RD_0LB1LE_1LE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2155_18 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RC_1LD0LE_0RF1LE_0LG0LB_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2155_19 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RC_1LD0LE_1LB0LB_1LF1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2155_20 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_1RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_1LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2155_21 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA0RC_0LA1LD_---1RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RA0LC_0RA1RD_---1LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2155_22 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LE_0LB0RC_------") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2155_23 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RD0LC_0LB1RE_0RA---_1RA---_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0LD0RC_0RB1LE_0LA---_1LA---_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2155_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LA0LF_---1LE_------") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.
