(* BEC7_1575.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1575) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1575_00 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LA1RF_1LB0LD_1LD1RE_0RG---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LE_0RA1LF_1RB0RD_1RD1LE_0LG---_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1575_01 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_0LE1LF_---1RF_1LG0LF_1LA0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1575_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LD0LE_---1LF_1LG0LF_1LA0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1575_03 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LF0LF_1RG1LD_---1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1575_04 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD1RF_0RG1LE_1RC0LE_1LF0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD1LF_0LG1RE_1LC0RE_1RF0LB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1575_05 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_1LC1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_1RC1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1575_06 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RB_0RA1LG_1LF---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD1LB_0LA1RG_1RF---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1575_07 : ~halts (TM_from_str "1RB1RE_0RC0RE_0RD0LC_1LE0RA_0LF0RF_1LC1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_0LD0RC_1RE0LA_0RF0LF_1RC1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1575_08 : ~halts (TM_from_str "1RB1RE_1LC---_0LD1LC_0RE0LC_1RF0RA_1RB1RG_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0RD1RC_0LE0RC_1LF0LA_1LB1LG_0LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1575_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RC0LD_0LC1RE_0RF---_1LD0RG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LC0RD_0RC1LE_0LF---_1RD0LG_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1575_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LG_0RF1RA_1LC0RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RG_0LF1LA_1RC0LC_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1575_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LB_0RF0RD_1RG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RB_0LF0LD_1LG0LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1575_12 : ~halts (TM_from_str "1RB1RE_1RC0LD_0RD0RG_1LA1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RD_0LD0LG_1RA1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1575_13 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RC_1LE0LD_0RA0RB_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LC_1RE0RD_0LA0LB_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1575_14 : ~halts (TM_from_str "1RB1RE_1RC1LA_0RD0RG_1LA1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RA_0LD0LG_1RA1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1575_15 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0RG_1RE---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RF_1LD0LG_1LE---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1575_16 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0RA_1RE0LF_1LF0RD_0RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1LD0LA_1LE0RF_1RF0LD_0LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1575_17 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1RE1LF_0LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1LE1RF_0RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_1575_18 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD1RA_1LE0RG_1RB0LE_1LB1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_1RD1LA_1RE0LG_1LB0RE_1RB1LD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A E E (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1575_19 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1LE---_1LA1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1RE---_1RA1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1575_20 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LC1RB_1LA0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RC1LB_1RA0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1575_21 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1LD_1RA0LE_0LD---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1575_22 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD0LC_1RE0LB_0LF0RA_1RE0RG_0RC---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1575_23 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC1LB_0RF1LG_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC1RB_0LF1RG_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1575_24 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LG1LD_1RE1LD_0RF0RE_0LB0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
