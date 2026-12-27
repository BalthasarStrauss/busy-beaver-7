(* BEC7_457.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 457) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_457_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1LB0LC_1LE0RF_1LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_1RB0RC_1RE0LF_1RA0LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_457_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RB0RF_0RG1RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LB0LF_0LG1LE_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_457_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LC_1LG1RF_0RA---_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RC_1RG1LF_0LA---_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_457_03 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE1LG_1RA1RF_0RA---_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE1RG_1LA1LF_0LA---_0LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_457_04 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RG_1RE---_1LF1RE_0LA0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD0LG_1LE---_1RF1LE_0RA0RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_457_05 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RC_1LE1RD_1LF1RG_0RD0LF_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LC_1RE1LD_1RF1LG_0LD0RF_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_457_06 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_457_07 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_457_08 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0LE0RG_0LA0LE_1LE1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0RE0LG_0RA0RE_1RE1LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_457_09 : ~halts (TM_from_str "1RB0RF_0RC0RF_1LD---_1LE0LE_0RA1LC_1LG1RF_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LF_1RD---_1RE0RE_0LA1RC_1RG1LF_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_457_10 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RD_1LE1RA_1RB0LE_1RB1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LD_1RE1LA_1LB0RE_1LB1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_457_11 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1RA_1LE1RD_0RC0LE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1LA_1RE1LD_0LC0RE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_457_12 : ~halts (TM_from_str "1RB0RF_1LB1RC_0RE0RD_1LA1RD_1LD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1LC_0LE0LD_1RA1LD_1RD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_457_13 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1RC_1LE0LD_0RF1LC_1RA0RG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1LC_1RE0RD_0LF1RC_1LA0LG_1RF0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_457_14 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_0RE0LA_1RA1LA_0RG---_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_0LE0RA_1LA1RA_0LG---_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_457_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE1LG_1LF1LE_1LC0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE1RG_1RF1RE_1RC0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_457_16 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0LF0LB_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0RF0RB_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_457_17 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA1LC_1RG---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA1RC_1LG---_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_457_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE0LC_0RA1LF_1RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE0RC_0LA1RF_1LA0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_457_19 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_1LE1LG_1RF1LC_---0RA_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_457_20 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0RE_1LA1RE_---1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0LE_1RA1LE_---1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_457_21 : ~halts (TM_from_str "1RB0RF_1RC0RD_0RD0RB_1RE0LB_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_0LD0LB_1LE0RB_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_457_22 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LC0RD_1LA1RD_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_0RC0LD_1RA1LD_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_457_23 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RB_0RA0LE_0LD1LC_1LA1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0LB_0LA0RE_0RD1RC_1RA1LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_457_24 : ~halts (TM_from_str "1RB0RG_0LC1RE_0RA1RD_0LE1RC_1LF1RE_0RD0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LE_0LA1LD_0RE1LC_1RF1LE_0LD0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
