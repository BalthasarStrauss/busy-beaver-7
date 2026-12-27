(* BEC7_350.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 350) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_350_00 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_---0LE_0LF1RG_1RA---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_350_01 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_---1LC_1LG1RF_1RE1RC_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_---1RC_1RG1LF_1LE1LC_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_350_02 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD1RF_1LB1LA_---0LD_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_350_03 : ~halts (TM_from_str "1RB1LE_0LC0LB_1LD1LB_1RA---_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_350_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_0RA1LA_0LF---_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_350_05 : ~halts (TM_from_str "1RB1LE_1LB1LC_1RD0LA_---0RB_0LF1LE_1RG0LE_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_350_06 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB---_1RF1LE_0RG0RF_0LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_350_07 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1RC0LF_1RE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_350_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0LG_1LA0RC_1RA0RF_1RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_350_09 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LE1LD_1LC---_1LF0LE_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_350_10 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_---0RA_1LA0LB_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_350_11 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_---1LA_0RE0LB_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_350_12 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RB_1LA0LD_0LF0LA_1LG0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LB_1RA0RD_0RF0RA_1RG0LB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_350_13 : ~halts (TM_from_str "1RB1LE_1RC1LG_0LD0RC_0RA0LE_0LG1LF_1LD---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_350_14 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0RA_1RE1RD_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_350_15 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE1LD_0RB0LF_1RB1LE_1LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_350_16 : ~halts (TM_from_str "1RB1LF_0LC1LF_1LD1LB_1LE0LB_1RD---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_350_17 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA0RB_1LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_350_18 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_0RF1LC_1LA1LG_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_350_19 : ~halts (TM_from_str "1RB1LF_0RC1LC_0LD1RE_1RE---_0LA0RE_1LA1LG_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_350_20 : ~halts (TM_from_str "1RB1LF_1LC---_0RC1RD_1LA1LE_1RC0LE_0LG1LG_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_350_21 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LA1RD_1RE0RD_1RC1RG_1LA0LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RA1LD_1LE0LD_1LC1LG_1RA0RF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F A [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_350_22 : ~halts (TM_from_str "1RB1LF_1LC1RG_---0LD_1RE0RD_1LF1RD_1LA0LF_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_---0RD_1LE0LD_1RF1LD_1RA0RF_0LG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_350_23 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RC_0LE0LD_0RF1RC_1RG---_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1LC_0RE0RD_0LF1LC_1LG---_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_350_24 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1LC_0LE0RD_0RC1LA_1RC0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.
