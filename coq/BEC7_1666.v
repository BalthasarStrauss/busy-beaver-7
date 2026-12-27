(* BEC7_1666.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1666) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1666_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_0LE1LB_1LA1LE_0RG1RA_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1666_01 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LB_0RE0LD_1LC1RF_0RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD1RB_0LE0RD_1RC1LF_0LB1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1666_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1RA_1LE0RC_1LA1LF_1LA1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1666_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_1RF0LG_0LE---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1666_04 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1LA0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1666_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0RA_1LE1RD_0LF0LE_0RA1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0LA_1RE1LD_0RF0RE_0LA1RD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1666_06 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD1RG_1RE1RD_1LA0RD_0LA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LC_0RD1LG_1LE1LD_1RA0LD_0RA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1666_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_1LG0LA_---1RC_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1666_08 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LG_1RE0RD_1LA1RD_0LB0LG_1LC0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1666_09 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0RG_1LF0LE_---1LC_1LA0RC_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1666_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1666_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1666_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE1RG_0LA1LE_0LB1RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1666_13 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD1RG_1LE0RD_0LE0LA_0RC1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD1LG_1RE0LD_0RE0RA_0LC1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1666_14 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RE1RD_1RC---_1LF0RE_0LF0LA_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1LE1LD_1LC---_1RF0LE_0RF0RA_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1666_15 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB0RB_1LC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1666_16 : ~halts (TM_from_str "1RB0LG_0RC1LG_1LD---_1RE1LD_0LF0RE_1RD1LA_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1666_17 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RD_1LE1RA_0RF0LE_0LA0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LD_1RE1LA_0LF0RE_0RA0LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1666_18 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LA0LD_1RE0LD_0RE0RF_0LB1RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1666_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1RE1LD_0RB0RF_1LC1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1666_20 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RA1RD_1LF0RE_0RD---_0LF1LG_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LA1LD_1RF0LE_0LD---_0RF1RG_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1666_21 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB0LE_1RF0RB_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1666_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LC---_0LA---_0LF1LA") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1666_23 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD0RG_0LF1LE_---1LC_1LA1LF_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1666_24 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LF1LD_0LE0RF_1LC0LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
