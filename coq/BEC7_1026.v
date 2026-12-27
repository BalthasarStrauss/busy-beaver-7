(* BEC7_1026.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1026) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1026_00 : ~halts (TM_from_str "1RB0RD_0LC0RF_0RD0LC_1LE1LA_1LC1RE_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_0LD0RC_1RE1RA_1RC1LE_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1026_01 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_0RF0LE_0LG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_0LF0RE_0RG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1026_02 : ~halts (TM_from_str "1RB0RD_0RC1RD_0RD---_1LE0RB_1LF1RE_0RG0LF_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LD_0LD---_1RE0LB_1RF1LE_0LG0RF_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1026_03 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA0LB_1RE0RF_1RC0LD_0RD0RG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1026_04 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1026_05 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD1RC_0LE0LD_0RF0LC_0RG---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD1LC_0RE0RD_0LF0RC_0LG---_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1026_06 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA---_1LE1RD_1LA0LE_1RG0LA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA---_1RE1LD_1RA0RE_1LG0RA_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1026_07 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LE1LD_0LB1RG_1RF1LE_0RA0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1026_08 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_1LC0LD_1RF0RA_1LG1RG_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1026_09 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RG_1RC0RF_---1RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LG_1LC0LF_---1LE_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1026_10 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RG_1LE1LA_1RF0LE_0RC1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LG_1RE1RA_1LF0RE_0LC1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1026_11 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LC1LD_1RA1RB_1LF1RE_1RA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RC1RD_1LA1LB_1RF1LE_1LA0RC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1026_12 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB0LE_1LF1RG_0RE---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB0RE_1RF1LG_0LE---_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1026_13 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1LB_1RA0RF_1LE1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1RB_1LA0LF_1RE1LG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1026_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RG_1RF---_1RA0RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LG_1LF---_1LA0LG_0LE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1026_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RD0LC_0LE1LE_1RA0RF_0LB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1LD0RC_0RE1RE_1LA0LF_0RB1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1026_16 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RE0RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1026_17 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD0RE_1LB1RD_1RA1LE_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD0LE_1RB1LD_1LA1RE_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1026_18 : ~halts (TM_from_str "1RB0RF_0RC1LC_1LD1LG_1LE1LB_1RA0LD_0RA1RE_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1026_19 : ~halts (TM_from_str "1RB0RF_0RC1LG_0LC1LD_1LE1LB_1RA0LD_0RA1RE_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1026_20 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RD_1RB0LE_0RG---_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LD_1LB0RE_0LG---_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1026_21 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD1RC_1LE0RD_0LF0LE_0RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD1LC_1RE0LD_0RF0RE_0LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1026_22 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD1RC_1LE0RD_1RB0LE_1RG0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD1LC_1RE0LD_1LB0RE_1LG0LD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1026_23 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE---_0LE1LC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE---_0RE1RC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1026_24 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE1LA_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE1RA_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
