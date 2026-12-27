(* BEC7_1042.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1042) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1042_00 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RF1LA_1LE---_0LB0LE_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1042_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0LD_1LA0LG_0RB1RA_1LD---_0RF0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1042_02 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_0LE1LA_1LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1042_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LE_1LA0LC_0LB1LE_0RB0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1042_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA---_0LE1LD_1RF1LE_0RB0RF_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1042_05 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0LC_---1LC_1RF1LE_0LG0RF_1RE1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1042_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LE0RD_1LC1RG_1RC0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LF_1RE0LD_1RC1LG_1LC0LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D E [0] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1042_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LE_0LA1LC_0RB1RF_0RG---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RE_0RA1RC_0LB1LF_0LG---_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1042_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LF1RF_1RB1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RF1LF_1LB1LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1042_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_0LF1RA_0LA0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_0RF1LA_0RA0LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1042_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_0LG1RF_1RB---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_0RG1LF_1LB---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1042_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD1RB_1RE1LA_1LF1RE_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_0LD1LB_1LE1RA_1RF1LE_0RA0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1042_12 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_---0LE_0LF1RC_1LA0LF_0RG1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1042_13 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_0RB1LA_1RF0LG_1LD0RF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1042_14 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RA_1LB1RD_0RF1RE_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LA_1RB1LD_0LF1LE_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1042_15 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD1LC_1RE1LA_1RF1LG_1LC0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1042_16 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1LA1RC_1LD0LE_0RF0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RF_1RA1LC_1RD0RE_0LF0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1042_17 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LC1LF_1RF0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1042_18 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1LF_0LA0RD_1LF---_1LC1RB_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1042_19 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_1LA1RF_1RC0LG_---1RD_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1042_20 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RE0LD_0LC1LB_1RA1RF_0RG0RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LE0RD_0RC1RB_1LA1LF_0LG0LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1042_21 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LC0LD_1RE1LD_1LF1RG_---1RA_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RC0RD_1LE1RD_1RF1LG_---1LA_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1042_22 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG0LD_0LE---_1LA1LE_0RB1RF_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1042_23 : ~halts (TM_from_str "1RB0LE_1LC1LE_0RC0RD_1LA1RD_1LF1LB_0LG---_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1042_24 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LC_1LE0RB_1LF0RG_1LB0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RC_1RE0LB_1RF0LG_1RB0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
