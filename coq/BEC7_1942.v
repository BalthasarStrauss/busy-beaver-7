(* BEC7_1942.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1942) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1942_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LC_0LC1LE_1RC0LG_1LA0RF_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1942_01 : ~halts (TM_from_str "1RB0LE_0LC0RA_0LD1LC_1RE1LG_1RF0LF_1LC0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1942_02 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_0LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1942_03 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LD0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1942_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LG_1LA0RB_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1942_05 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_0LB1LA_1RF0LG_1LB0RF_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1942_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RC_1LA1RC_1LF0LA_0RD1LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LC_1RA1LC_1RF0RA_0LD1RA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1942_07 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RC_0LA0LD_1LF1LA_1RG---_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1LC_0RA0RD_1RF1RA_1LG---_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1942_08 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RF1LD_1RA0LB_0LC0RE_1RE1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1942_09 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD1LB_1LF0LE_1LD---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1942_10 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RE1LF_1RB0LG_1RA0RE_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1942_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_1LE1LB_1LA0LG_0RB1RA_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1942_12 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LC_1LB1RE_1RF0RA_0RG---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RC_1RB1LE_1LF0LA_0LG---_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1942_13 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RA---_1LF1LA_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1942_14 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LG1LA_1LA0RD_0LF0RE_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1942_15 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RC_1LF1LD_---1RG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA0LC_1RF1RD_---1LG_1LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1942_16 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1RA_1LE1LC_1RB1LF_1LG0RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1942_17 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LC_1LG1RA_1LA1LE_0RB1RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1942_18 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1942_19 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1RC0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1942_20 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF1LG_1RC0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1942_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE0LA_0LF0LG_1LA0RE_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1942_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RG0LE_---1LF_1LA0LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1942_23 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD0LA_1LB0RC_1RD1LF_---1LB_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1942_24 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0LE_0RF1LC_1RD0LC_0RG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0RE_0LF1RC_1LD0RC_0LG0LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
