(* BEC7_133.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 133) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_133_00 : ~halts (TM_from_str "1RB1RA_1LC0RB_0RA1LD_1LE0LD_0RF0LD_0RG1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0LA1RD_1RE0RD_0LF0RD_0LG1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_133_01 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RE1LD_0RB0LD_1RF0LG_1RA---_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LE1RD_0LB0RD_1LF0RG_1LA---_0LF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_133_02 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_0RG1RF_0LB---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_0LG1LF_0RB---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_133_03 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RB_1RF0LE_0LD1LC_---1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LB_1LF0RE_0RD1RC_---1RG_0RB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_133_04 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LC_0RA1LC_1RF0RE_1RG1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0RC_0LA1RC_1LF0LE_1LG1LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_133_05 : ~halts (TM_from_str "1RB1RA_1RC1LG_0RD0RC_0LE0LA_0LF---_1LD1RG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_133_06 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD---_1LE0RG_1RA0LF_0LE1LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD---_1RE0LG_1LA0RF_0RE1RD_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_133_07 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD1RA_1LB0RG_0LB0LF_1RC---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD1LA_1RB0LG_0RB0RF_1LC---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_133_08 : ~halts (TM_from_str "1RB1RB_1LB0LC_1RD0RC_1LE1RC_1LF0LE_1RA0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB0RC_1LD0LC_1RE1LC_1RF0RE_1LA0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_133_09 : ~halts (TM_from_str "1RB1RC_0LC0RA_---1RD_1LE1RC_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_---1LD_1RE1LC_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_133_10 : ~halts (TM_from_str "1RB1RC_0LC0RB_1RA1LD_0LE1LD_1RA0LF_---1LG_1RF1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_133_11 : ~halts (TM_from_str "1RB1RC_0LC0RB_1RF1LD_0LE1LD_1RA0LF_1RB1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_133_12 : ~halts (TM_from_str "1RB1RC_0RC1LE_1RD1LC_0LB0RD_0LF1RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_133_13 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF0RB_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF0LB_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_133_14 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF0RB_---1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF0LB_---1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_133_15 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_0RA1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_133_16 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RF_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LF_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_133_17 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0RD_1LE0RE_1RF0LE_0RG1RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LF0LD_1RE0LE_1LF0RE_0LG1LF_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_133_18 : ~halts (TM_from_str "1RB1RC_1LC1LG_0RA0RD_1LF1RE_0RD---_0LF0LB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0LA0LD_1RF1LE_0LD---_0RF0RB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_133_19 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LC_1RF0LE_0LD1LD_0RF1RG_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_133_20 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LG_1LE0RA_1LF1RE_0RG0LF_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD0RG_1RE0LA_1RF1LE_0LG0RF_1RE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_133_21 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA---_1LE0RA_1LF1RE_0LG0LF_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_1RA---_1RE0LA_1RF1LE_0RG0RF_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_133_22 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LC_0RF0LE_1LB1RE_1RE0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RC_0LF0RE_1RB1LE_1LE0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_133_23 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RD1LB_1RA0RD_1LB1LF_0LG1RC_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_133_24 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC0LD_1RE1RB_1RA---_1LC0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC0RD_1LE1LB_1LA---_1RC0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
