(* BEC7_1920.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1920) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1920_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB0RA_1LA0RG_0RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1920_01 : ~halts (TM_from_str "1RB0LE_0LC1LE_1LD1RC_1RF1LA_---1LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1920_02 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1RE---_0LE1RF_0LG0RB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1920_03 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1RD_1LA1LD_0LD1LG_1LA0RF_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1920_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1LA1RC_1LD0LA_0RF0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RF_1RA1LC_1RD0RA_0LF0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1920_05 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_0LD1LA_1RF1RC_1RG---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LB_0RD1RA_1LF1LC_1LG---_0RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1920_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_0LE1LB_1LA1LG_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1920_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LC_0RE1LB_1RF1RD_1LC1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RC_0LE1RB_1LF1LD_1RC1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1920_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RC_0LA1LD_0LG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA0LC_0RA1RD_0RG0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1920_09 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RA_1LA0RC_0LA0LF_1RG1RC_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LA_1RA0LC_0RA0RF_1LG1LC_1LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1920_10 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD1LG_0LA0RD_---1LF_0LG0RE_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1920_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_1RA1LD_1RA0LD_1RA0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_1LA1RD_1LA0RD_1LA0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1920_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LB_1LA1LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1920_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF---_0LG0LF_0RB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1920_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RB1LE_0LF0RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1920_15 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE1RG_1RF1LA_1LF0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1920_16 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD0LA_1LB0RC_1RD1LF_---1LB_0LB0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1920_17 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD1LC_0LB0RD_1LF0LA_1LC0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1920_18 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RF_0LB1LD_1RD1RC_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RA0LF_0RB1RD_1LD1LC_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=01 d1=01 *)
Lemma bec7_1920_19 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LA_1LA0RC_0LA1LF_---1LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RA_1RA0LC_0RA1RF_---1RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1920_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LA_1LA0RF_1LF1LD_1RD1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RA_1RA0LF_1RF1RD_1LD1LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1920_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RF_1LA0RC_1LC1LD_1RD0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LF_1RA0LC_1RC1RD_1LD0RA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1920_22 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_1LE1LC_0LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1920_23 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE0RA_0LC---_1LA0RE_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1920_24 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1LA_0LC0LE_1RF---_0LG1LF_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
