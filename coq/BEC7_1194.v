(* BEC7_1194.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1194) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1194_00 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RE1LD_1RE1LA_1RF0LF_1LB0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1194_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_1LE1RB_1LF1RE_1LC0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LB_1RE1LB_1RF1LE_1RC0RF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1194_02 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1194_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_0RE1LB_1LA1LE_0RB1RA_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1194_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RE1LD_0LE1LB_1LA1LE_0RG1RA_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1194_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RD1RC_1LE1RA_1LF1RA_1RC0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0LD1LC_1RE1LA_1RF1LA_1LC0RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1194_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1LD_1RA1LB_1LA1LF_1LA---_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1194_07 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LE1RD_0RB0RD_1LF---_1LA0LC_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1194_08 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD0LB_1RA1LD_1RF1LE_0RA0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1194_09 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0LC_1LB1RE_---0RF_0RG1RA_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0RC_1RB1LE_---0LF_0LG1LA_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1194_10 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA0RF_0LA1LD_1RD1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA0LF_0RA1RD_1LD1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1194_11 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD0RC_0LA---_0RA1LF_1RG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1194_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RC_0LD0LA_1RF0RB_1RE1LB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LC_0RD0RA_1LF0LB_1LE1RB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1194_13 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD---_1RE1LB_1RF1LG_0LD0RF_1LE1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1194_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LG_1LA0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1194_15 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1RC0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1194_16 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RB1LE_1RG0LF_1RG---_0LG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1194_17 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1RB0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1194_18 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1RF0LG_0LD1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1194_19 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1RE_1LF0LA_1LA0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1194_20 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RD_1LA0RC_0LF1LF_1LB1LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1194_21 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD1RC_0RE0LD_0LC1RF_0RG---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD1LC_0LE0RD_0RC1LF_0LG---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1194_22 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RA0LD_0RB1LE_1LC1LG_1LA0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1194_23 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1RA1LE_0LB---_1LA0LG_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1194_24 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1RA1LE_1LD---_1LA0LC_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
