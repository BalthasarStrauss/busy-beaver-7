(* BEC7_562.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 562) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_562_00 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0RG_1RE0LE_1LF1LC_1RA1LE_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_562_01 : ~halts (TM_from_str "1RB0RA_1RC0LG_0RD0RA_1LE---_1LF0LG_1RC1LE_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_562_02 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_1RB0LE_---1LC_1LB0RG_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_562_03 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LF_1RE0LC_0LC---_1LG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_562_04 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LC0LD_1LE1LF_1RA1LD_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_562_05 : ~halts (TM_from_str "1RB0RB_1LB1RC_1RA0LD_---0LE_1LF1LC_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_562_06 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD1LA_0RA0LE_1LG1LF_0LC---_0LD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_562_07 : ~halts (TM_from_str "1RB0RC_1LA---_1RD0LC_0RE1RD_1LF1RF_1LC1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LD0RC_0LE1LD_1RF1LF_1RC1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_562_08 : ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_1RA0LA_1RF1RD_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LE1RD_1LA0RA_1LF1LD_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_562_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_0LB0RF_1RA0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_0RB0LF_1LA0LG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_562_10 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LC_0RE0LB_1RF---_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_0RD0RC_0LE0RB_1LF---_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_562_11 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_0LF0LE_0LG1LC_0RE---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_562_12 : ~halts (TM_from_str "1RB0RC_1RC1RE_0LD0RC_1RA1LE_1LG0RF_---0LE_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_562_13 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_1RF0LE_0RC1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_1LF0RE_0LC1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_562_14 : ~halts (TM_from_str "1RB0RD_1LC1RB_---0LD_1RA1RE_1LF0RG_0LF0LA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_---0RD_1LA1LE_1RF0LG_0RF0RA_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_562_15 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LA0RC_1LE0LD_1LF---_1LG1LA_1RC1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_562_16 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LA1RF_0LB1LE_1LB0RG_---1RB_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RA1LF_0RB1RE_1RB0LG_---1LB_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_562_17 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LE_1RD0LF_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_562_18 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LA0RC_1LE1RF_1LF---_1LB0LG_0LB0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_562_19 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB---_1RG0RF_---1RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB---_1LG0LF_---1LE_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_562_20 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RG_1RC---_1LF1RE_0LA0LF_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA0LG_1LC---_1RF1LE_0RA0RF_1LE1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_562_21 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_0LA1RG_1LF1RE_0LA0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_0RA1LG_1RF1LE_0RA0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_562_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB0LE_1RF1RG_0LE0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB0RE_1LF1LG_0RE0RA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_562_23 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_0LD1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_0RD1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_562_24 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LC1LA_---1RE_1RF0LA_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_0RC1RA_---1LE_1LF0RA_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
