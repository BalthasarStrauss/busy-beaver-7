(* BEC7_1914.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1914) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1914_00 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LG_0RF---_1RD1RE_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RG_0LF---_1LD1LE_0LF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1914_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_1RA1LC_0RF0RD_0LC0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_1LA1RC_0LF0LD_0RC0LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1914_02 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_1LA0LG_1LF0RE_0LF0LA_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA0RG_1RF0LE_0RF0RA_0LC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1914_03 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF1RG_1LA0LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1914_04 : ~halts (TM_from_str "1RB1RE_1RC1LF_0RD0LA_1LB0RC_0LB---_0LB1LG_0RB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1914_05 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1914_06 : ~halts (TM_from_str "1RB1RE_1RC1RE_0RD---_1LA1RD_0RF1LG_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_0LD---_1RA1LD_0LF1RG_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1914_07 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD0RF_0LD0LA_1LD0RE_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD0LF_0RD0RA_1RD0LE_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1914_08 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0RB_1LA---_1LF0RE_0LF0LA_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD0LB_1RA---_1RF0LE_0RF0RA_0LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=10 d1=10 *)
Lemma bec7_1914_09 : ~halts (TM_from_str "1RB1RF_0LC1RG_---0LD_1LE0LA_1LF1LD_0RB1RE_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat E G A [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1914_10 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD---_1LB0RA_0LB0RA_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD---_1RB0LA_0RB0LA_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1914_11 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE0LA_0RD0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE0RA_0LD0RE_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1914_12 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LE0RE_---1LC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RE0LE_---1RC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1914_13 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1LE1RG_0LE0LA_1LE0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1RE1LG_0RE0RA_1RE0LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1914_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0LG_1RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0RG_1LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1914_15 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1RE---_0LE1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1LE---_0RE1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1914_16 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1RC_0RE1LA_---1LB_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1LC_0LE1RA_---1RB_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1914_17 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LG1RD_1RE1LD_0RF0RE_0LB0RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1914_18 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_0LB1RE_1LB---_1LG0RG_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_0RB1LE_1RB---_1RG0LG_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1914_19 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE0LD_1LE0LC_0RA1LD_1RE0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1LE0RD_1RE0RC_0LA1RD_1LE0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1914_20 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD0RD_1RE1RD_1LB---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_1LD0LD_1LE1LD_1RB---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1914_21 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD0RD_0RE1RD_1LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD0LD_0LE1LD_1RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_1914_22 : ~halts (TM_from_str "1RB1RG_0LC0RC_0LD1LB_1RE0LF_0RA1RE_1LC1LC_0RE---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] [1;0;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1914_23 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LD1LB_1LE1LC_1RF0LE_0RF0RG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1914_24 : ~halts (TM_from_str "1RB1RG_0LC1RD_0LC0LD_0RE1LA_1RF---_1LD1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LD_0RC0RD_0LE1RA_1LF---_1RD1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
