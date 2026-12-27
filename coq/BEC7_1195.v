(* BEC7_1195.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1195) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1195_00 : ~halts (TM_from_str "1RB0LF_0RC---_1LC1RD_0RE0LC_0RF1RE_1LG0LA_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RC1LD_0LE0RC_0LF1LE_1RG0RA_1RA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1195_01 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RB_0RE0RC_1LA1RG_1LA0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LB_0LE0LC_1RA1LG_1RA0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1195_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0LD_0LC0LA_0RB1RA_0RB1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0RD_0RC0RA_0LB1LA_0LB1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=00 d1=1 *)
Lemma bec7_1195_03 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RB0LB_1RA0LE_0LD---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1195_04 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD1LC_1RE0LG_0RE1RA_0LD1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1195_05 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RE1RD_1RA1RE_1LF1RC_0LA0LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0LE1LD_1LA1LE_1RF1LC_0RA0RD_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1195_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD1RB_1LE1LD_1RC1LA_1LD0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D B C [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1195_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LC0LD_1RE1RA_0RA---_1LG0LF_0LE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1195_08 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE1RA_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=2 qL=- d1=10 *)
Lemma bec7_1195_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0LG_1LF1LE_---1LC_1LA0RA_0RD1LC") c0.
Proof. solve_becpos7_vm 1000%N 2%nat A B (@nil Sym) (@nil Sym) [1;1] [1;0] [1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1195_10 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LD0RC_0RA0LE_0LA1LE_---0LG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1195_11 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_1LB1LF_0RB1RA_1LC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1195_12 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_1RE0RD_0LE1LF_0LA0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1195_13 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD0RD_0LE---_1RA1LF_1RA0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1195_14 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0LE_1LC---_1RF0LA_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1195_15 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_---1LE_0LA1LB_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_---1RE_0RA1RB_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1195_16 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LC_0LB0RD_0LF1LC_1LC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1195_17 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD0RB_1LE1LD_1LA0LF_1RG1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1195_18 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RF_1RE1RD_1RF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LF_1LE1LD_1LF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1195_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA1LD_0RB1LF_0RC0LE_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1195_20 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1RD_0LE1LD_1RF0LG_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1195_21 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LC_1LE1LF_1LA---_0RB1RA_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1195_22 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1RE---_1RF1LE_0RB1LA_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1195_23 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA1LD_1LE1LB_1LF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1195_24 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_0LE---_1RF1LE_0RA0RF_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
