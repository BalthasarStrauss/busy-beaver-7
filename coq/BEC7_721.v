(* BEC7_721.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 721) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_721_00 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RD_1LA0RG_0LA0LF_1RA1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LD_1RA0LG_0RA0RF_1LA1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_721_01 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LC_0LA0LF_1LC1LA_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_721_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1LF_0LA0RD_---1LB_1LC0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_721_03 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RF_1LE1RG_0LA1LB_1RG---_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD1LF_1RE1LG_0RA1RB_1LG---_0LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_721_04 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1LA0LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_721_05 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF0LG_1LA0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_721_06 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0RC_1LA1RD_0LF1LE_1LG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_721_07 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1RG1RA_0LA1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1LG1LA_0RA1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_721_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_---0LE_0LD1LF_1LA0RB_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_---0RE_0RD1RF_1RA0LB_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_721_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RC_1LA0RC_0LA1RF_0LF1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LC_1RA0LC_0RA1LF_0RF1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_721_10 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1RA1LE_0LB---_1LA0RE_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_721_11 : ~halts (TM_from_str "1RB0LF_0LC1LF_0RC0RD_1LE1LG_1LA---_1RD1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_721_12 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RD1LC_1RE0RD_0LF0RD_1LA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_721_13 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RD1LC_0LE0RD_1RC1LA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_721_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0LD_1LE1RG_0RF0LE_1RB1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LF0RD_1RE1LG_0LF0RE_1LB1LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_721_15 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RE1LA_0LC0RD_1RD1LE_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_721_16 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LA0RD_1RC1RE_1RC---_0LA1LC_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1RA0LD_1LC1LE_1LC---_0RA1RC_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_721_17 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LC0LG_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_721_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RG1RE_1LA0LE_---1LE_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_721_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RG1RE_1LA0LG_1LE0RB_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_721_20 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0RD_1LG1LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_721_21 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0RA---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LA---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_721_22 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LE1LA_0RB0LA_1LF---_1RG0LD_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_721_23 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RD1LC_0LE0RD_0RC1LF_0LA1LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_721_24 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD1RA_1RE---_1RF0RC_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_0RD1LA_1LE---_1LF0LC_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
