(* BEC7_265.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 265) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_265_00 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA1RC_1RC1RE_---1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RD_1RA1LC_1LC1LE_---1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_265_01 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0LG_0LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0RG_0RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_265_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA0RD_1LE1RD_0LC0LE_---1RG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA0LD_1RE1LD_0RC0RE_---1LG_1RC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_265_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_1RE1LB_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_1LE1RB_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_265_04 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_1RA0RG_1RB---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_1LA0LG_1LB---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_265_05 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD0LC_1LE0LD_0RF0RB_0RA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD0RC_1RE0RD_0LF0LB_0LA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_265_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_---0RF_1LG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1RG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_265_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_---0RF_1RG0RA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LG0LA_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_265_08 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RE_1LA1RE_---1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LE_1RA1LE_---1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_265_09 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RB_0RE0LD_1LC1RA_0RB---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LB_0LE0RD_1RC1LA_0LB---_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_265_10 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RB_0RE0LD_1LC1RA_0RB---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LB_0LE0RD_1RC1LA_0LB---_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_265_11 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RB_1RA0LE_0LD1LC_1RG1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LB_1LA0RE_0RD1RC_1LG1LD_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_265_12 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RB_1RA0LE_0LD1LC_---1LB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LB_1LA0RE_0RD1RC_---1RB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_265_13 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LC_0RE1RA_1RE1RF_1LB0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1LD0RC_0LE1LA_1LE1LF_1RB0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_265_14 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0RF_1LE1RD_0LE1LA_0LC---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD0LF_1RE1LD_0RE1RA_0RC---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_265_15 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RE1LD_1LC0LD_1LG0RB_0LG---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_0LE1RD_1RC0RD_1RG0LB_0RG---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_265_16 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0RA_1RF0LE_0LB---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LA_1RE0LA_1LF0RE_0RB---_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_265_17 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD---_0LD1LA_0RF1RC_0LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD---_0RD1RA_0LF1LC_0RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_265_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1LD1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1RD1LE_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_265_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE0LD_0RF0LC_1RA0LE_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_1RE0RD_0LF0RC_1LA0RE_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_265_20 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LC1LB_0RF---_1RB1RA_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0RC1RB_0LF---_1LB1LA_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_265_21 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE1LC_0RF---_1LC0RG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE1RC_0LF---_1RC0LG_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_265_22 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_0LE1LC_0LF0RF_1RG---_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_0RE1RC_0RF0LF_1LG---_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_265_23 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1RF0LE_0LD1LC_1RC1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1LF0RE_0RD1RC_1LC1LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_265_24 : ~halts (TM_from_str "1RB1RG_1RC1RG_1RD---_1LE1RD_1LF0LE_1RA0RG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LG_1LD---_1RE1LD_1RF0RE_1LA0LG_0LF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.
