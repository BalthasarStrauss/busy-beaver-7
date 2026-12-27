(* BEC7_2012.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2012) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2012_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2012_01 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_---0LE_1RF0LB_1RB1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2012_02 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LB1LE_0LF---_1LG0LA_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_2012_03 : ~halts (TM_from_str "1RB1LE_0LB1RC_0LD1RB_0RF1RE_1LA0RD_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_0RD1LB_0LF1LE_1RA0LD_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2012_04 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1LD_1LF1LD_0LG---_0LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2012_05 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RC_0LA1LD_0LA1LF_1LD0LB_1LD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2012_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LE0RE_0LA1LF_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2012_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LA_1RF---_1LA0LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2012_08 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA0LF_1LF0LF_---1RB_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2012_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RC1RD_0LF1LE_1RB1LE_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2012_10 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1RC_1RG1RE_1LF0RE_0LF1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1LC_1LG1LE_1RF0LE_0RF1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2012_11 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE1RB_0LF0LA_1RG0LE_0RG1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2012_12 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD1RC_1LE0LD_1RF1RC_1RG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD1LC_1RE0RD_1LF1LC_1LG0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2012_13 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RC_1LE1RD_0LF0LE_1RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LC_1RE1LD_0RF0RE_1LB1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2012_14 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RB_0RA0LE_0LD1LC_1RB---_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0LB_0LA0RE_0RD1RC_1LB---_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2012_15 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RF1LD_0LE1LA_1LB0RE_1RE0LD_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_2012_16 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LF0LD_0LE---_0RB0RE_1LA1LF_0LC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F E B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2012_17 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RF_1LE0LD_1LB1LD_1LG0RF_0LA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_2012_18 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA0LE_---0RF_1LB0LF_1LA0RF") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2012_19 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA1LE_0LF0RE_0LG---_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2012_20 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RC_1LE0RD_0LE1LF_1RF1RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LC_1RE0LD_0RE1RF_1LF1LB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2012_21 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1RD_1LE0RD_0LE0LC_0RG1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1LF1LD_1RE0LD_0RE0RC_0LG1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2012_22 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD1RC_0RE0RC_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RC_1LD1LC_0LE0LC_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2012_23 : ~halts (TM_from_str "1RB1LG_1LC0LG_1RA1RD_0RA1LE_1LF1RE_1LC0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RG_1LA1LD_0LA1RE_1RF1LE_1RC0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2012_24 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LG1LD_0LE---_1RF1LE_0RA0RF_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
