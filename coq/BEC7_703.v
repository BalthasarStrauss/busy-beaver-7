(* BEC7_703.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 703) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_703_00 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1RC_1LE1LG_0LA0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_703_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RG_1LA1LE_0LE1LA_0RB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0LG_1RA1RE_0RE1RA_0LB1RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_703_02 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RD1LA_1RE0LF_1LB0RE_1LG1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_703_03 : ~halts (TM_from_str "1RB0LD_0LC1RF_1RD1LC_0LE0RB_1LA1LE_0LG0RF_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_703_04 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RF_1LE1RG_1RB0LE_---1RA_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LF_1RE1LG_1LB0RE_---1LA_0LG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_703_05 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_0LF1LE_1LF0LB_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_703_06 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD0LD_1LE1LB_0LB---_0RF1RG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_703_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_0RD0RE_1LF1LG_0LG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_703_08 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_1RF1LE_1LD1LG_---0RC_0RB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_703_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_0LA1RE_1LE1LC_1RC0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LF_0RA1LE_1RE1RC_1LC0LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_703_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_0LF1RA_0LA0RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_0RF1LA_0RA0LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_703_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0LC_1RG1LE_0LF0LB_0LB---_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_703_12 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1RG1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_703_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1LE1LG_1LA1LE_0RB1RA_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_703_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LE1LB_1LA1LG_0RB0LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_703_15 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_0LC1LA_1RF0LG_1RB0RF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_703_16 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RG1LD_1RE1LA_---0LF_1LB0RF_1RF1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_703_17 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LE0RE_1RB0LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RE0LE_1LB0RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_703_18 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA1LE_1LG1LF_1LC0LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_703_19 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1LC_1RA0RA_0LG0RF_0LD---_0LF0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_703_20 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RA---_1LF1LA_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_703_21 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD1LC_0RD1LA_0LF1LG_1RD0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_703_22 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD1LG_0LA0RD_---1LF_---0LG_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_703_23 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE0LC_1LA1LF_0RD1LD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_703_24 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.
