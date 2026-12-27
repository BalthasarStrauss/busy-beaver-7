(* BEC7_298.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 298) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_298_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LC_0RF1RE_1RF1RG_1RB1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RC_0LF1LE_1LF1LG_1LB1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_298_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0LB_---0LE_1RF0LE_0RF0RG_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_298_02 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD---_1LA0LC_1RF1LE_0RG0RF_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_298_03 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_1RE0LC_1RF0LE_0RF1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_298_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LD_0LE1LD_1RF1LE_0RG0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_298_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_0LE1LG_1RF1LE_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_298_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LD_0LE1LD_1RF1LE_0RG0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_298_07 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0RC_1LE1RC_1LF0LE_0RG1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0LC_1RE1LC_1RF0RE_0LG1RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_298_08 : ~halts (TM_from_str "1RB1LC_1LC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_298_09 : ~halts (TM_from_str "1RB1LC_1RC0LF_0LD0RG_1RA0LE_0LG1LA_1LB0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_298_10 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD0RG_0LE1LA_0RA---_1LB1LF_0RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_298_11 : ~halts (TM_from_str "1RB1LD_0LB1LC_1LD1RG_1LE0LD_0RF1LF_---1RA_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1RC_1RD1LG_1RE0RD_0LF1RF_---1LA_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_298_12 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RE1RD_1RC0LD_0LA1LB_0RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1LE1LD_1LC0RD_0RA1RB_0LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_298_13 : ~halts (TM_from_str "1RB1LD_0LC1RF_0LE0LD_1LB0LG_1LA1LE_0RA0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_298_14 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RE_0LA0LF_1LD0RE_1LG0LF_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_298_15 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1LF_0LA1LE_0LD1RC_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_298_16 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_---0RE_1LC1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_298_17 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_0LF1LC_0RC1RF_0LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_298_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LD_0LF1LE_1RB1LE_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_298_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LC_1LF1RG_0RB---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_298_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE0LE_0RF1LG_0LD1LA_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_298_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LB0LF_0RG1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_298_22 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RG0RF_1LA0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LG0LF_1RA0RA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_298_23 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RF_1LB1LA_---0LF_0LA0RG_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_298_24 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0LD_1LE1LC_1LF---_1RG1LE_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
