(* BEC7_304.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 304) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_304_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LA0LD_0LE1LD_1RF1LD_0RG0RA_0RE0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_304_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_1LA0LF_1RB1LE_1RE0LG_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_304_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0LD_1LB1LB_1LF1LE_1RB0LE_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_304_03 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_1LA0LE_1RF1LC_0LC0RG_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_304_04 : ~halts (TM_from_str "1RB---_0LC1LF_0LE1LD_0LB0LE_1RA0RD_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_304_05 : ~halts (TM_from_str "1RB---_0LC1LF_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_304_06 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RD_1LB1RE_0RF1RE_1LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LD_1RB1LE_0LF1LE_1RD0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_304_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LB_1RE1RD_1LC0RG_0LB0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RB_1LE1LD_1RC0LG_0RB0RB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_304_08 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RC_0LD1LE_1RF0LD_0RB1RA_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LC_0RD1RE_1LF0RD_0LB1LA_1LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_304_09 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RB_0LB1RC_1LF---_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LB_0RB1LC_1RF---_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_304_10 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_1LE1RC_0RG0LF_1LE0LF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_1RE1LC_0LG0RF_1RE0RF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_304_11 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_0RE1LD_1RF0LC_1RC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LG_0LE1RD_1LF0RC_1LC0LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_304_12 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0LB_1RE0LA_0LD1LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_304_13 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_0LB1LB_0LA1LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_304_14 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1RC_0RE0LD_1RF1RA_0LB0RA_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1LC_0LE0RD_1LF1LA_0RB0LA_1LC0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_304_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LE0LD_1LA1RE_1LE0LF_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_304_16 : ~halts (TM_from_str "1RB---_1LC0RE_0LF1LD_0RD1LA_1LB0RB_1LF0LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_304_17 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC0RD_0RB0LF_0LE1RA_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC0LD_0LB0RF_0RE1LA_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_304_18 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1RE1LE_0LB1RF_0LA0RG_1RG0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_304_19 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RD0RE_1LF1RE_1RF0LG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LD0LE_1RF1LE_1LF0RG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_304_20 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0RA0RF_0LG1RF_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0LA0LF_0RG1LF_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_304_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RG_1RB0LF_1RD1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LG_1LB0RF_1LD1LG_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_304_22 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_0RD0RE_1LF1RE_1LA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_304_23 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1LE1RD_1RF0LE_0LF0RA_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1RE1LD_1LF0RE_0RF0LA_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_304_24 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RB_1RE0RA_1LF0LB_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1LD1LB_1LE0LA_1RF0RB_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
