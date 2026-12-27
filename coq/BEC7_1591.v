(* BEC7_1591.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1591) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1591_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE1LB_0RB0RE_0LG1RD_0LE---") c0.
Proof. solve_becpos7_vm 1000%N 4%nat C B (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1591_01 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LE_0LE0LC_1LA1LG_1RB0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1591_02 : ~halts (TM_from_str "1RB1LC_0LC0RB_0LA1RD_1LE---_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1591_03 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_0RE0RD_1LF0LG_0LE0LC_1RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1591_04 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LD_0LE1LD_1RF1LE_0RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1591_05 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD0LC_1LE---_1RF0LD_1RG0LF_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1591_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0LD_0LE1LD_1LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1591_07 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0RC_0RB1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1591_08 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0RF_---0LE_1LB0LE_1RG0RF_0LA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F G [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1591_09 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0LD_1RE1LC_0LF0RE_1LG0LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1591_10 : ~halts (TM_from_str "1RB1LD_0LC1RD_0LC1LA_0RE1RG_1RF---_1LC1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LD_0RC1RA_0LE1LG_1LF---_1RC1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1591_11 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RC_1LE0RC_1LG0LF_0LE1LD_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LC_1RE0LC_1RG0RF_0RE1RD_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1591_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RD_1LE1RF_0LE0LA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0LD_1RE1LF_0RE0RA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E A [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1591_13 : ~halts (TM_from_str "1RB1LD_1LC---_0RF1RA_1LE1RD_1LC0LE_0RG1RC_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_0LF1LA_1RE1LD_1RC0RE_0LG1LC_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1591_14 : ~halts (TM_from_str "1RB1LD_1LC---_1LA0LD_0LE1LD_1RF1LE_0RG0RF_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1591_15 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LG0LD_1LA0LD_1RF0RE_0LG1RE_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1591_16 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LD0LC_0RE1LF_1RF1RG_0LD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RD0RC_0LE1RF_1LF1LG_0RD0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1591_17 : ~halts (TM_from_str "1RB1LD_1LC1RG_---0RD_0LB0LE_1LF0LF_1LA0LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1591_18 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_1LF1LE_0LF---_1RG0LA_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1591_19 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_1RA0LE_1RF1LG_0RG0RC_1LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1591_20 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RG_1RF1LE_0LB---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1591_21 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LF0LE_1LB1RE_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1591_22 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1LE1LB_1LF0LE_1LG1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1591_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RG_1LA0LE_1LD1LF_0LD---_1LD0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1591_24 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RB_1LG1LE_0LF1LD_0RC0RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
