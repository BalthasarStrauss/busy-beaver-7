(* BEC7_817.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 817) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_817_00 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LC_1RA0LA_1LF---_1LG0LE_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_817_01 : ~halts (TM_from_str "1RB0RE_1LC1LE_---0LD_1RD1LB_1RF1RA_1LG1RE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_---0RD_1LD1RB_1LF1LA_1RG1LE_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_817_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1LE0RF_0RF0RB_1RA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1RE0LF_0LF0LB_1LA1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_817_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE0LD_1LB0LD_0RF0RB_0RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE0RD_1RB0RD_0LF0LB_0LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_817_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_1LD1RF_0RB0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_1RD1LF_0LB0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_817_05 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_0RG0RF_1LD1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_0LG0LF_1RD1LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_817_06 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0LE0RC_0RF1LG_1RA1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0RE0LC_0LF1RG_1LA1LE_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_817_07 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LG_1RA1RF_0RA---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RG_1LA1LF_0LA---_0LG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_817_08 : ~halts (TM_from_str "1RB0RE_1RC---_0LC0LD_1RA1LD_1RF1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RC0RD_1LA1RD_1LF1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_817_09 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD0RB_0RF1LE_1LG1LF_0LA1LF_0LC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_817_10 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LD0RC_1RB1LE_---0LF_1LG1LA_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_817_11 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0RG_1LA1LB_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD0LG_1RA1RB_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_817_12 : ~halts (TM_from_str "1RB0RF_0LB0LC_1RD1RE_1RA1RG_1LB0RE_1LC1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0RC_1LD1LE_1LA1LG_1RB0LE_1RC1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_817_13 : ~halts (TM_from_str "1RB0RF_0LC---_0RD1LC_1RE0LB_1RF1RG_1RA0RC_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0LD1RC_1LE0RB_1LF1LG_1LA0LC_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_817_14 : ~halts (TM_from_str "1RB0RF_0LC0LD_1LE1LA_0LB1LB_1LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_817_15 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0LE1RG_0LA0LE_1LE1RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0RE1LG_0RA0RE_1RE1LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_817_16 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0LC0LG_1RF---_1LE1RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0RC0RG_1LF---_1RE1LA_0RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_817_17 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LE1LD_0LB---_0LF1RA_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_817_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RF0LD_1RE0LC_1RB1RF_0RG---_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LF0RD_1LE0RC_1LB1LF_0LG---_1RE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_817_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_0RE0RG_1RD0RF_1RA---_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE0LG_1LD0LF_1LA---_0RA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_817_20 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0LA0RA_1RG1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0RA0LA_1LG1LA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_817_21 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0LB0RA_1RG1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0RB0LA_1LG1LA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_817_22 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RA0LD_1RE0LG_1RA0RC_1RE---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0LA0RD_1LE0RG_1LA0LC_1LE---_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_817_23 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_0RE1RG_0LA1RE_1LC1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_1RA0RC_0LE1LG_0RA1LE_1RC1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_817_24 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD0RB_0RA0LE_0LD1LC_0RB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD0LB_0LA0RE_0RD1RC_0LB1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
