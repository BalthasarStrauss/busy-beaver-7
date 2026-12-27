(* BEC7_1853.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1853) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1853_00 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD0RC_0LE0LA_0LF---_1LD1RG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1853_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RF_1LA0RC_0LA1LD_0LB---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LF_1RA0LC_0RA1RD_0RB---_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1853_02 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_1LE1RB_0LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1853_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA0LD_0RE1LC_1RA0RD_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1853_04 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_1LE1LA_0RF---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1853_05 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RB_1LE1RC_0LA0LE_0RB0LG_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LB_1RE1LC_0RA0RE_0LB0RG_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1853_06 : ~halts (TM_from_str "1RB0LF_1LC---_1LD1RD_0RE0RC_0RF1RE_1LG0LA_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1RD1LD_0LE0LC_0LF1LE_1RG0RA_1RA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1853_07 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD1LB_1RE0RD_1LA0RG_1LD0LB_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1853_08 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RG0LD_0RE0RD_1LF1RD_0LB---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1853_09 : ~halts (TM_from_str "1RB0LF_1LC1RA_---1LD_1RE1LC_0RE1LA_0LG1LA_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1853_10 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RD0RC_1RE---_0LF0RB_0LF0LG_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1853_11 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LG0LD_1RE1RB_1RA0RF_0RB1RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_0RG0RD_1LE1LB_1LA0LF_0LB1LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1853_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RA_1LE1LD_0LA---_1LA0LG_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1853_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RA1LE_1RA1LE_---0LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1853_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LB_1LG1LB_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1853_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0RC0LA_---1LG_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1853_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LD_---1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1853_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RC_1RD0RE_0LF1LB_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1853_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LD1LE_1RD0LA_1LG1LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1853_19 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LD0RC_0LA0LE_1RG1RF_0RB---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1853_20 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RC_0LE1RG_1LA---_0LD1LE_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1853_21 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LF_1RE1RG_1LA0RB_0LA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0RF_1LE1LG_1RA0LB_0RA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1853_22 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD---_1RE1LD_1LA0RE_1LG1LG_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1853_23 : ~halts (TM_from_str "1RB0LG_0LB1LC_1LA0RD_1RC0RE_0RD1RF_0RC0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1RC_1RA0LD_1LC0LE_0LD1LF_0LC0LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1853_24 : ~halts (TM_from_str "1RB0LG_0LC0LG_1LD1LB_1LE0LB_0RF---_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
