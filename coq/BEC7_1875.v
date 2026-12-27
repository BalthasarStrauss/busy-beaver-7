(* BEC7_1875.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1875) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1875_00 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD0RG_1LB0RE_1LF1RE_0RC0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD0LG_1RB0LE_1RF1LE_0LC0RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1875_01 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD0RC_1LE1RC_---0LF_1LD0LA_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1875_02 : ~halts (TM_from_str "1RB0LB_1RC1RF_0RD---_0RE0RC_1LA0LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_0LD---_0LE0LC_1RA0RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1875_03 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD0RC_0RE1RE_0LF1LG_1LG---_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1875_04 : ~halts (TM_from_str "1RB0LC_0LA0LG_1LD0LG_1RE1LA_1RF1LE_0LD0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1875_05 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LD0LC_1LE0RG_1RF---_1LA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1875_06 : ~halts (TM_from_str "1RB0LC_0LB1RC_1LA1LD_0LE0RC_1RF0LD_0RF1RG_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1875_07 : ~halts (TM_from_str "1RB0LC_1LA0LG_0LD0RE_0RE---_0RF0RE_1LG1RE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_0RD0LE_0LE---_0LF0LE_1RG1LE_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1875_08 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0LG_1RE1LD_0LF0RE_0RD0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1875_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1RE0RF_1RB1RC_0LG1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1LE0LF_1LB1LC_0RG1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1875_10 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA1LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1875_11 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RF0LD_0RE---_0RB0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1LF0RD_0LE---_0LB0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1875_12 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LG_1LE1LA_1RF0LD_0LA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1875_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1875_14 : ~halts (TM_from_str "1RB0LD_0LC1RF_---0LD_0LE1LG_1LA1LE_1LA0RF_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1875_15 : ~halts (TM_from_str "1RB0LD_1LC---_1RD0LC_0RE1RA_1RE1RF_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LD0RC_0LE1LA_1LE1LF_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1875_16 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RC1LA_1RE1LD_---1RF_1RD1LG_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1875_17 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RG_0LA0RE_1LF1RC_1LC---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LG_0RA0LE_1RF1LC_1RC---_1LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1875_18 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1LF1RF_1RB0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1RF1LF_1LB0LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1875_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1RC1RF_1RB---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1LC1LF_1LB---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1875_20 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1RC1RF_1RF1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1LC1LF_1LF1LE_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1875_21 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD0RC_0RG1LE_1LA1LF_0LB---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1875_22 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LD1RD_1LE---_1LA1LF_1LA1LB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1875_23 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB---_1LF1RE_1RG0LF_0RG0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1875_24 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA1LG_1LA1LD_0RG1RA_1LE0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
