(* BEC7_2117.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2117) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2117_00 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF1LF_---1RG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF1RF_---1LG_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2117_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_1LE0LD_0RA0RF_0RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_1RE0RD_0LA0LF_0LA0RG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2117_02 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RG_1LA1LE_---1LD_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2117_03 : ~halts (TM_from_str "1RB1RE_1RC0RC_1RD1RG_1LA0RG_1LF0RE_0LF0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LC_1LD1LG_1RA0LG_1RF0LE_0RF0RA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2117_04 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD0RG_1LA1RB_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_1LD0LG_1RA1LB_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2117_05 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RA1RD_1LE0RD_0LE0LC_1LC0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_1LA1LD_1RE0LD_0RE0RC_1RC0LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2117_06 : ~halts (TM_from_str "1RB1RF_0RC1LB_0RD1RE_1LE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RB_0LD1LE_1RE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2117_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC1LB_1RA1RG_1RB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RC1RB_1LA1LG_1LB1LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2117_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_0LD1RA_0LE0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_0RD1LA_0RE0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_2117_09 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RF1LD_1LE0LD_0RA0LD_0RG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0LF1RD_1RE0RD_0LA0RD_0LG1LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_2117_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0LC1LB_0RF---_1RF1RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE0RD_0RC1RB_0LF---_1LF1LA_1LB1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2117_11 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LC0LD_1RE1RF_1RA---_1LC0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LD_0RC0RD_1LE1LF_1LA---_1RC0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2117_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RE1LC_1RB0RA_0RG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RC_1LE1RC_1LB0LA_0LG0RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2117_13 : ~halts (TM_from_str "1RB1RF_1LC1RG_---1RD_1LE1RD_0LE1LA_1LE0RF_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_---1LD_1RE1LD_0RE1RA_1RE0LF_0LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2117_14 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LA_1LE1RD_1LF0LE_0RA0LG_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RA_1RE1LD_1RF0RE_0LA0RG_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_2117_15 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RC_1LE1RA_0LC1LD_0LG0LE_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2117_16 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RC_1LE1RA_0LC1LD_0LG0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2117_17 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RC_1LE1RA_0LG1LD_1LE0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2117_18 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD0RD_1LE1RD_---1RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_1LD0LD_1RE1LD_---1LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2117_19 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RC_0RB1LE_1LD0LE_0RG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LC_0LB1RE_1RD0RE_0LG0LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2117_20 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RB_0RA0LE_0LD1LC_---1LG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LB_0LA0RE_0RD1RC_---1RG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_2117_21 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0RG_1LE0LD_1RA0RF_0RE0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0LG_1RE0RD_1LA0LF_0LE0RC_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_2117_22 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD---_0RD1LE_0RA0LB_0RA1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2117_23 : ~halts (TM_from_str "1RB1RF_1RC1RE_0RD0LB_1LA1RD_1LC---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_0LD0RB_1RA1LD_1RC---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2117_24 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1RA1RE_1LF0RE_0LF1LD_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD1LC_1LA1LE_1RF0LE_0RF1RD_0LC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
