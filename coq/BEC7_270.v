(* BEC7_270.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 270) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_270_00 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE---_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_270_01 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RC_0LE0LD_1RF1LE_1RG0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LG0LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_270_02 : ~halts (TM_from_str "1RB0LE_1LC---_1RA1LD_1LC0LB_1RF1LE_0RG0RF_0LA0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_270_03 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD0LB_1RA0RG_1RF1LE_0RA0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_270_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1RE1LC_0LF1LA_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_270_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LC_0RE0RD_0LF1RG_0LA---_0LG0RE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_270_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RC_0LA1LD_---1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA0LC_0RA1RD_---1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_270_07 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1LF_0LA0RD_1LB0RC_1LC0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_270_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LB_1LG0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_270_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LF_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_270_10 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB0RE_1LF0LG_1LA0RA_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_270_11 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_0RF0LG_0LB0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_270_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LB0LF_1LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_270_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE0RD_1LF1LA_0LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_270_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE1LF_1LF1LA_1RF1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_270_15 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0LF_0LB1LA_0RC0RE_1RE1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_270_16 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD1RG_0LA0RD_0LF1LB_1RC1LB_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_270_17 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RB_1RF0LE_0LA1LC_---1RG_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LB_1LF0RE_0RA1RC_---1LG_1LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_270_18 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD---_1LB0RF_0LA1RF_1LA0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD---_1RB0LF_0RA1LF_1RA0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_270_19 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_---0LE_0LD1LF_1LA0RB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_---0RE_0RD1RF_1RA0LB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_270_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_0LF0LE_0LA1LC_0RG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_0RF0RE_0RA1RC_0LG---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_270_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RF_1LA0RG_0LA1LE_---0RD_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LF_1RA0LG_0RA1RE_---0LD_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_270_22 : ~halts (TM_from_str "1RB0LF_0LC0LF_1LD1LB_1LE0LB_1RB---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_270_23 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RA0LD_0RB1LE_1LC0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_270_24 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF1LD_1LE1LE_1LC---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
