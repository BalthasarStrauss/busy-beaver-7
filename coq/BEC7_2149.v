(* BEC7_2149.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2149) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LC_1LE1RG_1RF1RE_1LB0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RC_1RE1LG_1LF1LE_1RB0LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2149_01 : ~halts (TM_from_str "1RB---_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RG---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LG---_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2149_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LE1LD_0LC0LB_1RF1LE_1RB0RF_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2149_03 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RB_1RE1RB_1RF---_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LB_1LE1LB_1LF---_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2149_04 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RB_1LE1LG_1LF1LE_1RC0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_05 : ~halts (TM_from_str "1RB---_1LB1LC_0LD---_1RE0LD_0RE1RF_1LG0RF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_06 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LC_0RD1RE_1LF0RE_0LB1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2149_07 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_1LB---_1RF0RE_0LF1LG_0LB1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_08 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RB_---1RF_0RG0RB_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LB_---1LF_0LG0LB_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_09 : ~halts (TM_from_str "1RB---_1LC1RB_1LG0LD_1LE1LD_1RF0LE_0RF0RB_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2149_10 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_---0RF_1LC0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_---0LF_1RC0LG_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2149_11 : ~halts (TM_from_str "1RB---_1LC1RG_0RC1RD_0RF1LE_1LC0LE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LC1LD_0LF1RE_1RC0RE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2149_12 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1LE_0LF1LC_1RB1LE_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_13 : ~halts (TM_from_str "1RB---_1RC0RD_1RD---_1RE1RD_1LF0RE_0LF0LG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1LD---_1LE1LD_1RF0LE_0RF0RG_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_14 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1LE_1LB1RD_---1LC_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0LD1RE_1RB1LD_---1RC_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_15 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LB_1LF---_0LB0LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_16 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1LF0LG_---1RG_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_17 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RG_0RE---_1LF1RE_0LB0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LG_0LE---_1RF1LE_0RB0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2149_18 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LC_---1RG_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RC_---1LG_1LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2149_19 : ~halts (TM_from_str "1RB---_1RC1RD_0RD---_1LE0RB_1LF1RE_0LG0LF_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_0LD---_1RE0LB_1RF1LE_0RG0RF_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2149_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_---0RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0LF_---0LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2149_21 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD1RA_0RE0LD_1LC1RF_---0RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD1LA_0LE0RD_1RC1LF_---0LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2149_22 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2149_23 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LC_0LE0RF_1RF---_0RA0LB_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RC_0RE0LF_1LF---_0LA0RB_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2149_24 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_0RD1RE_0RA0LE_1RA---_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_0LD1LE_0LA0RE_1LA---_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.
