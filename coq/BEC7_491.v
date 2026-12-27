(* BEC7_491.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 491) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_491_00 : ~halts (TM_from_str "1RB0RG_0RC0RG_1RD0LD_1LE0LC_0LF1LC_1RA---_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_491_01 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RC_1RD0LE_---1RF_1LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LC_1LD0RE_---1LF_1RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_491_02 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_1LE1RF_1RB0LE_1RA0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_1RE1LF_1LB0RE_1LA0RD_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_491_03 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA1RC_0RE1LC_0LF---_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RA1LC_0LE1RC_0RF---_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_491_04 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_1LE1RB_0LF0LE_0RA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_1RE1LB_0RF0RE_0LA0RC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_491_05 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_1LE1RB_0LF0LE_0RA1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_1RE1LB_0RF0RE_0LA1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_491_06 : ~halts (TM_from_str "1RB0RG_1LC0LA_1LD1RC_1LE0LD_0RE1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_1RD1LC_1RE0RD_0LE1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_491_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_0RE0LD_1LC1RF_0LE0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_0LE0RD_1RC1LF_0RE0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_491_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE1LC_0RF1RD_0LC0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1LE1RC_0LF1LD_0RC0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_491_09 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0LE0LD_1RE0RF_1RF0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0RE0RD_1LE0LF_1LF0LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_491_10 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_1RF1LF_1RA0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_1LF1RF_1LA0LD_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_491_11 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0RC_1LB1RF_0RE1LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0LC_1RB1LF_0LE1RA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_491_12 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RF_1RA1RF_0RA0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LF_1LA1LF_0LA0RB_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_491_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RD0LC_1LE1RF_1LC1RE_---0RA_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_0LD0RC_1RE1LF_1RC1LE_---0LA_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_491_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1RD_1LE1RD_0RB0LE_0LE0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1LD_1RE1LD_0LB0RE_0RE0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_491_15 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RC_1LE0LD_0RF0RB_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD1LC_1RE0RD_0LF0LB_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_491_16 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RB_0LD1LE_---1LF_1RC1RG_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LB_0RD1RE_---1RF_1LC1LG_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_491_17 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RB_0RA0LE_0LD1LF_1LD---_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LB_0LA0RE_0RD1RF_1RD---_0LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_491_18 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RE_0LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LE_0RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_491_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE---_1LF1LG_1RA0LG_0RD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_491_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1RG1LB_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_491_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LF_0LF0RG_1RA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_491_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_0LF1RE_1RA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_491_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1RA0LF_1LE1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_491_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RE1LF_0LG0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
