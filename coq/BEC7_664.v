(* BEC7_664.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 664) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_664_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1LA1RC_1LD0LE_0LB0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RF_1RA1LC_1RD0RE_0RB0LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_664_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LB_1LE---_1LF0LE_1RF1RG_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_664_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LG1LD_0RA1LB_1LA0RC_0RB1RA_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_664_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_1LE1LB_1LA1LG_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_664_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RG0LD_0LE0LC_0LF0RA_1RF0RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1LG0RD_0RE0RC_0RF0LA_1LF0LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_664_05 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA0RC_0LF1LD_---0LE_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA0LC_0RF1RD_---0RE_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_664_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_1RA1LD_1RA0LD_0RC0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_1LA1RD_1LA0RD_0LC0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_664_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD1LC_0LG1LE_1LA1LE_0RB1RA_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_664_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF1LG_1LA0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=0011 *)
Lemma bec7_664_09 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RG_1LA0RF_0LA1RD_---0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LG_1RA0LF_0RA1LD_---0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G A E [1] [0] [0;0;1;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_664_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0LC_1LF0LE_---1LC_1RG1LF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_664_11 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA1LD_0LE1LB_0LF---_1LA0LF_0RB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_664_12 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD---_1RE0RF_1LF1RD_1LG0LA_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD---_1LE0LF_1RF1LD_1RG0RA_0LG1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_664_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RD1LC_1LF1LA_---1RA_1RG1LD_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_664_14 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1RG_1LF1RE_1RD0RD_0LA1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD1LG_1RF1LE_1LD0LD_0RA1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_664_15 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LC0RD_1LA0RE_1RD1RE_0LA1LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RC0LD_1RA0LE_1LD1LE_0RA1RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_664_16 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD---_1LE0RB_1LA0LA_0LE1LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD---_1RE0LB_1RA0RA_0RE1RD_0RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_664_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0RC_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_664_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF1LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_664_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE0RA_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_664_20 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LC_1RE1LC_0RA0RE_1RA0LG_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat C E A [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_664_21 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_1RE0RD_0LE1LF_0LA1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_664_22 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RD1LC_1RE0RD_0LE1LF_0LA1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_664_23 : ~halts (TM_from_str "1RB0LG_0LC1RD_0LC1LA_1RE0RE_0RF1RE_1LC0RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LD_0RC1RA_1LE0LE_0LF1LE_1RC0LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_664_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1RC1LB_1RD---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.
