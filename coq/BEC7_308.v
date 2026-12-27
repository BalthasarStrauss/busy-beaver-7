(* BEC7_308.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 308) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_308_00 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1LC_1LE0RD_1RF---_0LC1RG_0LC0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C D G [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_308_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA1LD_1LA0RE_0LD1LG_1RD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_308_02 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LB_1RE0RC_0LA1LD_1LD1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C D [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_308_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RB1RF_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_308_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0LB_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_308_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RE1LE_0LG0RA_1LA---_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_308_06 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0RF0LA_1LG1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_308_07 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1RG_0LG1LA_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_308_08 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE0RC_0LA1LE_0LG1LB_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_308_09 : ~halts (TM_from_str "1RB0LG_0LC0LD_1LE1LD_1LB0RF_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_308_10 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB1LF_1LC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_308_11 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RD1LC_0RE0RD_0LF1LC_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_308_12 : ~halts (TM_from_str "1RB0LG_0LC1LC_0LD1LC_1RE1LE_1RF1LA_1LC0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_308_13 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LF0RD_1RE1LD_0RB0RE_0LA1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_308_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LA_0RB1LA_0LF---_1RB0LD_1LA1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_308_15 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE1LD_0LB1LB_0RF1RA_---0RE_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_308_16 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0LC_0RE0LA_1RF0RE_1RA0RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0RC_0LE0RA_1LF0LE_1LA0LF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_308_17 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_1RD1LE_1LF0RF_0LA1LF_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_308_18 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LD---_1LE1RD_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_0RD---_1RE1LD_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_308_19 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD1RC_1LE0RA_1LF0RG_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD1LC_1RE0LA_1RF0LG_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_308_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB0LE_1RG1RF_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_308_21 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_308_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_1LE0RD_1RF1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_308_23 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LF1RD_0LE0RF_0LG1LB_1RA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_308_24 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_0RB1LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
