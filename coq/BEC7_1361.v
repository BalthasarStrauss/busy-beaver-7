(* BEC7_1361.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1361) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1361_00 : ~halts (TM_from_str "1RB0RD_1RC0RG_0RD---_1LE1RD_0LF0LE_1RA0RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_0LD---_1RE1LD_0RF0RE_1LA0LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1361_01 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE---_1LF0RF_1LA0LG_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1361_02 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LE_0LF0LG_---1LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1361_03 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1RE---_1LF1LF_1LG0RG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1361_04 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0RB_1RE1RA_0LF0RG_1LG0LF_0LA0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1361_05 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1361_06 : ~halts (TM_from_str "1RB0RE_1LC0RB_0RD1RC_1LE1RA_1LF0RG_1RC0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0LD1LC_1RE1LA_1RF0LG_1LC0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1361_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE0LD_1LB0LD_0RF0RB_0RG1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE0RD_1RB0RD_0LF0LB_0LG1RC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1361_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_0RF0RG_0LA1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_0LF0LG_0RA1LE_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1361_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB0LE_1LF1RG_0RE---_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB0RE_1RF1LG_0LE---_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1361_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RB0RF_1RG1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LB0LF_1LG1LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1361_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LE1RF_1LC1RA_1RG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RE1LF_1RC1LA_1LG0LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1361_12 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RF_1RD0RG_0LE1LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LF_1LD0LG_0RE1RC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1361_13 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE1RG_0RG0RF_1RD---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE1LG_0LG0LF_1LD---_1RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1361_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RD0LC_0LE0RC_0RF1LD_1RA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1LD0RC_0RE0LC_0LF1RD_1LA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1361_15 : ~halts (TM_from_str "1RB0RE_1RC0LD_0RD0RG_1LA1RD_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RD_0LD0LG_1RA1LD_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1361_16 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD0RB_0RF1LE_1LG1RF_0LA1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1361_17 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LE1LA_0RE---_1LC1RE_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LD_1RE1RA_0LE---_1RC1LE_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1361_18 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LC1LD_1LE1LB_1RA0LD_0RA1RE_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1361_19 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE0LG_0LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE0RG_0RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1361_20 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1RC_1RE0RF_1LA0LE_1LE1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_0RD1LC_1LE0LF_1RA0RE_1RE1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1361_21 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RA_0LF0LE_1RG1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LA_0RF0RE_1LG1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1361_22 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD1RA_1LE1RD_0RC0LE_1RG0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RD1LA_1RE1LD_0LC0RE_1LG0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1361_23 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RF1RD_1LA0LE_1LB1RE_1LE0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1LF1LD_1RA0RE_1RB1LE_1RE0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1361_24 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LD0LD_1RA1LC_1LF1LB_0LG0RF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
