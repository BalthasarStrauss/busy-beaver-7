(* BEC7_1351.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1351) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1351_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LB0LF_1LE1LD_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1351_01 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_0LF0RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1351_02 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE0LD_1RB0LF_---1LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1351_03 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RG_0RF1LE_0LD0LE_1LG---_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LG_0LF1RE_0RD0RE_1RG---_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1351_04 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF0RG_1LC1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF0LG_1RC1LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1351_05 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LA0RC_1LE0LD_1LA0LF_---1LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1351_06 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD1RF_0RE---_0RF1RA_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1LD1LF_0LE---_0LF1LA_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1351_07 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1RC_1RE1LA_1LF0RE_0LF1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1LC_1LE1RA_1RF0LE_0RF1RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1351_08 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1LE_1LG1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1RE_1RG1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1351_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LB_1RB1RF_1RA0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RB_1LB1LF_1LA0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1351_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_0LD1RF_0RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_0RD1LF_0LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1351_11 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1LD_1RA1RE_0RA0RF_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_---1RD_1LA1LE_0LA0LF_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1351_12 : ~halts (TM_from_str "1RB1RE_1LC1RB_---1LD_1RA0LE_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1351_13 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA1RE_0RF1LC_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA1LE_0LF1RC_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1351_14 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1LE1LF_0RF0RA_1LD1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1RE1RF_0LF0LA_1RD1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1351_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LG_0RF---_1RD1RG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RG_0LF---_1LD1LG_0RA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1351_16 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA1LC_0RF0RD_1RG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA1RC_0LF0LD_1LG0LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1351_17 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_1LF1RC_1LF0RA_1LG1RF_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LE_1RF1LC_1RF0LA_1RG1LF_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1351_18 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RC_0LE0LD_1RF1LF_0RA0RG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LC_0RE0RD_1LF1RF_0LA0LG_1LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1351_19 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RC_1LE1RA_0LG0RF_1LD0LF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1351_20 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RC_0LA1LD_1LA0LF_---1LG_1LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1351_21 : ~halts (TM_from_str "1RB1RE_1RC1LA_0RD0RG_1LA1RD_1LF0RE_0LF0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RA_0LD0LG_1RA1LD_1RF0LE_0RF0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1351_22 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD0RG_0RE1RB_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_1LD0LG_0LE1LB_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1351_23 : ~halts (TM_from_str "1RB1RE_1RC1RE_0LD0RD_1LA1RD_1LG0RF_0RE---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_0RD0LD_1RA1LD_1RG0LF_0LE---_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1351_24 : ~halts (TM_from_str "1RB1RE_1RC1RE_0RD0RG_1LA---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_0LD0LG_1RA---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
