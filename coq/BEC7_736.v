(* BEC7_736.v — 22 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 736) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_736_00 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RC_0LD0LE_1RA1LE_0LE0RG_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LC_0RD0RE_1LA1RE_0RE0LG_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_736_01 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RD_1LE0LD_1RF1LD_---0RG_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_736_02 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RD_1LE1RD_---1RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LD_1RE1LD_---1LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_736_03 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RD_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LD_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_736_04 : ~halts (TM_from_str "1RB1RF_1RC1LF_0LD0RC_0RB1LE_0LA0LA_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_736_05 : ~halts (TM_from_str "1RB1RF_1RC1RC_0RD---_1LE1RD_1RD1LA_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_0LD---_1RE1LD_1LD1RA_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_736_06 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RE_1LB---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LE_1RB---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_736_07 : ~halts (TM_from_str "1RB1RG_0LC0RB_0LE1LD_1LB---_1LF1LE_1RA1LC_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_736_08 : ~halts (TM_from_str "1RB1RG_0LC0RG_0RF1LD_0LE0LD_0LC1LA_0RG---_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LG_0LF1RD_0RE0RD_0RC1RA_0LG---_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_736_09 : ~halts (TM_from_str "1RB1RG_0LC1LG_0LE1LD_1LC0LD_1LF0RF_1LA---_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RG_0RE1RD_1RC0RD_1RF0LF_1RA---_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_736_10 : ~halts (TM_from_str "1RB1RG_0LC1RB_0RD1RC_1LE0RA_1LF1LC_0RB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LB_0LD1LC_1RE0LA_1RF1RC_0LB0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_736_11 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0LC_1LE1RF_1LC1RE_1LE0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0LD0RC_1RE1LF_1RC1LE_1RE0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_736_12 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RF_0RE1RD_1LF0RA_1LB1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LF_0LE1LD_1RF0LA_1RB1LD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_736_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RC_0LE0LD_1RA0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LC_0RE0RD_1LA0RF_1RE1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_736_14 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LE1LD_0LB---_0LF1LB_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_736_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1RC_0RB0LD_1RA1LF_1RF0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1LC_0LB0RD_1LA1RF_1LF0LA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_736_16 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LC1LB_0RF---_1RB1RA_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0RC1RB_0LF---_1LB1LA_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_736_17 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LB_1RB0RE_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RB_1LB0LE_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_736_18 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE0RB_1RF---_1RD0RA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE0LB_1LF---_1LD0LA_0RF1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_736_19 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB1RE_1LF---_0RD1RA_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RB1LE_1RF---_0LD1LA_1RG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_736_20 : ~halts (TM_from_str "1RB1RG_1RC0RD_0RD0RE_1LE1RA_1LF0LA_0RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_0LD0LE_1RE1LA_1RF0RA_0LD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_736_21 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
