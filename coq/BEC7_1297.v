(* BEC7_1297.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1297) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1297_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE0LE_1LA1LG_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1297_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1LD_1LE0LG_1LA1LC_0RB1RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1297_02 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA0RC_0LF1LD_1RA0LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA0LC_0RF1RD_1LA0RE_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1297_03 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA0RF_0LA1LD_1RD1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA0LF_0RA1RD_1LD1LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1297_04 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LF1LG_1LA1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1297_05 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD1LF_1LA1RE_---1LB_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1297_06 : ~halts (TM_from_str "1RB0LF_0LC0LF_1LD1LB_0LE0LB_0LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1297_07 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RE1RD_1RE1RG_1LA0RC_0LA1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LD_1LE1LD_1LE1LG_1RA0LC_0RA1RE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1297_08 : ~halts (TM_from_str "1RB0LF_0RC1RC_0RD0RB_1RE1LG_0LF0RC_---0LG_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat G C E [0;0] [1;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1297_09 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RG_0LD1RE_1RF---_0LA1LF_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LG_0RD1LE_1LF---_0RA1RF_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1297_10 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RG_0RE0RD_1RC---_0LA1RC_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LG_0LE0LD_1LC---_0RA1LC_1LC0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1297_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1RB1LB_0RB1RA_1LA1LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1297_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1297_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1RD1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C D [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1297_14 : ~halts (TM_from_str "1RB0LG_0LC0RB_1LF0RD_1RE1LD_0RB0RE_0LA1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1297_15 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LE1LF_0RB---_0LA---_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1297_16 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA1LD_0LE1LB_1RA---_0RB0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1297_17 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_0RE1LA_1RF1RC_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1297_18 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LG_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1297_19 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF1LD_0LE---_0LB0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1297_20 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_---0LE_1RF1LE_0RB0RF_0LD1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1297_21 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LF1LD_1RE0LD_0RE0RC_1LA---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1297_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LD_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1297_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_1LE1LF_1RF1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1297_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_0RF1LE_0LA0LA_0LD1RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
