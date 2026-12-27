(* BEC7_448.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 448) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_448_00 : ~halts (TM_from_str "1RB1RF_0LB1RC_1LD0RE_1LA1LD_---1RB_1LG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB1LC_1RD0LE_1RA1RD_---1LB_1RG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_448_01 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RG1LD_1RB0LD_1RF1LE_1RA1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LG1RD_1LB0RD_1LF1RE_1LA1LC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_448_02 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_1LC0RF_1RG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_1RC0LF_1LG0LA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_448_03 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_1RC0RF_0RG0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_1LC0LF_0LG0LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_448_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RC_0LD0LE_1RA1RC_---1LG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LC_0RD0RE_1LA1LC_---1RG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_448_05 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RC_0LD0LE_1RA1RC_---1RG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LC_0RD0RE_1LA1LC_---1LG_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_448_06 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE0LC_0LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE0RC_0RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_448_07 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1RE---_0RF0LB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1LE---_0LF0RB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_448_08 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1RC_0LE0LD_1RE0RF_1LG1RA_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RD1LC_0RE0RD_1LE0LF_1RG1LA_0RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_448_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1RC_1LE0LD_0RA0LF_0RG---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1LC_1RE0RD_0LA0RF_0LG---_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_448_10 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE1RG_0RA0LE_1RB0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0LA0RD_1RE1LG_0LA0RE_1LB0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_448_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD1RC_0RB0LD_1RA0LF_1RG0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD1LC_0LB0RD_1LA0RF_1LG0RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_448_12 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD1LB_1RE0LD_0RB1RE_1LE0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD1RB_1LE0RD_0LB1LE_1RE0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_448_13 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1RE0RB_0RG0RF_0LD1RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1LE0LB_0LG0LF_0RD1LA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_448_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RF0LD_1RA0LC_1RB0RF_0RG---_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_0LF0RD_1LA0RC_1LB0LF_0LG---_1RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_448_15 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RE_1LA1RE_---1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LE_1RA1LE_---1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_448_16 : ~halts (TM_from_str "1RB1RF_1RC0RD_1RD0LF_1RE1LD_1LA0RE_0LG1LC_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_448_17 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD1LG_1LE1RE_1RD0LF_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_0RD1RG_1RE1LE_1LD0RF_0LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_448_18 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RB_0RA0LE_0LD1LC_0LD1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LB_0LA0RE_0RD1RC_0RD1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_448_19 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RD_---1RE_1LA1LB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RB0LD_---1LE_1RA1RB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_448_20 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RE_---1RE_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RB0LE_---1LE_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_448_21 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RB_0LE---_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LB_0RE---_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_448_22 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LC_0RE1RA_1RE1RF_1LB0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1LD0RC_0LE1LA_1LE1LF_1RB0LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_448_23 : ~halts (TM_from_str "1RB1RG_0LC---_0RG0LD_1LE1RC_1LF1RE_0RD0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LG0RD_1RE1LC_1RF1LE_0LD0RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_448_24 : ~halts (TM_from_str "1RB1RG_0LC0RB_1LE1LD_0LB---_1RF1LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
