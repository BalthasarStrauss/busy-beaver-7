(* BEC7_881.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 881) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_881_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LG0LF_1LB1LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_881_01 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1RF0LF_---1LG_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_881_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_881_03 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_0LF1LC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_881_04 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RF_0RG1LE_1RC0LE_1RA---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LF_0LG1RE_1LC0RE_1LA---_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_881_05 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RE1RF_0LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LE1LF_0RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_881_06 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_1LC1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_1RC1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_881_07 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA0RC_1LE---_1LB0LF_0LD1LG_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_881_08 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA1LC_1RC1LE_---0LF_0LC1LD_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_881_09 : ~halts (TM_from_str "1RB1RE_0LC---_0LC1LD_1RA1RG_0RF1LE_0LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RC1RD_1LA1LG_0LF1RE_0RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_881_10 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RE1LD_1RB0LD_1RA1LF_0RG1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_1LE1RD_1LB0RD_1LA1RF_0LG1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_881_11 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RE1LD_0LC0LD_1RA1RF_1RG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LF_0LE1RD_0RC0RD_1LA1LF_1LG1LE_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_881_12 : ~halts (TM_from_str "1RB1RE_0LC1RC_0RG1RD_1LA---_1LF0RE_0LF1LA_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LC_0LG1LD_1RA---_1RF0LE_0RF1RA_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_881_13 : ~halts (TM_from_str "1RB1RE_0LC1RD_1LA1LC_1RE0RD_1LF0RG_---1LE_1RE1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_881_14 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD1RF_0LE1LG_1RB1LD_0RG---_1LA0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_881_15 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RG_1LE0LD_0RA1RF_1LD1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LG_1RE0RD_0LA1LF_1RD1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_881_16 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RB_0RA1LG_1RF---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD1LB_0LA1RG_1LF---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_881_17 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD1RA_1LA0LD_0RG1RF_0LF1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RB_1RD1LA_1RA0RD_0LG1LF_0RF1LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_881_18 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0RE1RG_1LF0RE_0LF0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0LE1LG_1RF0LE_0RF0RA_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_881_19 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1LG_---1RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1RG_---1LG_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_881_20 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD1RC_1LE0LD_0RA0RG_1RA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD1LC_1RE0RD_0LA0LG_1LA0LF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_881_21 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LC1LB_0LF1RG_1RA0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RC1RB_0RF1LG_1LA0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_881_22 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LC0LC_1RF---_1RG0RF_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RC0RC_1LF---_1LG0LF_1RD0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_881_23 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LC0LD_1RE1RB_1RF---_1RA1RB_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RC0RD_1LE1LB_1LF---_1LA1LB_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_881_24 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RA1LD_0LC0LD_0RF1RA_0RG0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_0LA1RD_0RC0RD_0LF1LA_0LG0LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.
