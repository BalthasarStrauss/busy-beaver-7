(* BEC7_829.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 829) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_829_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1LC_0LA1RF_0LC---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1RC_0RA1LF_0RC---_1RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_829_01 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1LG_1RE0LE_1LF0RE_0LC1LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_829_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LC1LA_0LB---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_829_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1RE1RG_1LA1LE_0RB1RA_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_829_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB0LG_1LA0RG_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_829_05 : ~halts (TM_from_str "1RB0LE_0LC1LC_0LD1LC_1RE1LG_1RF0LF_1RB0RF_---1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_829_06 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_1LG1LF_1RC0LB_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_829_07 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE---_0RG1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_829_08 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1LE1RG_0LA1LE_1RC1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1RE1LG_0RA1RE_1LC1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_829_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RE1LD_1LE1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_829_10 : ~halts (TM_from_str "1RB0LE_1LC1RA_0LD0LC_1RE0RB_1RF1RG_1RD0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0RD0RC_1LE0LB_1LF1LG_1LD0LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_829_11 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1LA_1LA0RD_0LG1LF_1LG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_829_12 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD0RC_0LA---_0RA1LF_1LG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_829_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1LD_1LE0LF_1LA1LC_0RD---_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_829_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_829_15 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_0RF0LG_0LB1RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_829_16 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA1LD_0LE1LB_0LF---_1LA0RD_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_829_17 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0LC_1LE0RE_1LF1RE_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA0RC_1RE0LE_1RF1LE_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_829_18 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_0RD1LA_1RB0RE_1RB0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_829_19 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LG_0LE0RD_0LA0LF_1RG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_829_20 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD---_1LE0LC_1RA1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_829_21 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LA1LG_0RB1RA_1LA1LC_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_829_22 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LD0RD_1RE0LD_0RB1RA_---1RG_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RD0LD_1LE0RD_0LB1LA_---1LG_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_829_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1LE1LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_829_24 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD0RD_---1LE_0RE0RA_1LG0LF_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.
