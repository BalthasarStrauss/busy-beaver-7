(* BEC7_668.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 668) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_668_00 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1LE1RA_1LC1RE_1RD0RG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LD0RC_1RE1LA_1RC1LE_1LD0LG_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_668_01 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1LG_1LA1RF_0RE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1RG_1RA1LF_0LE1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_668_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1RC_0RE0LD_0LB1RA_0RA1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1LC_0LE0RD_0RB1LA_0LA1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_668_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE1LF_1LC1LE_1RG0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE1RF_1RC1RE_1LG0LB_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_668_04 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RG0RA_1RE1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_1LE1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_668_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LC0RA_0RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RC0LA_0LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_668_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_1LA0LD_0RA1RG_0RA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_1RA0RD_0LA1LG_0LA0RC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_668_07 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0RE_1RE1RF_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0LE_1LE1LF_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_668_08 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RG_0RA0LE_0LD1LC_0RB1RD_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LG_0LA0RE_0RD1RC_0LB1LD_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_668_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RE_0LC---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD0LE_0RC---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_668_10 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RA_1LE0LD_1RB1LF_1RC1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LA_1RE0RD_1LB1RF_1LC1LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_668_11 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0LF_1LE0LD_1LF1LD_0LG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD0RF_1RE0RD_1RF1RD_0RG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_668_12 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD0RD_1RE1RD_1LA---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD0LD_1LE1LD_1RA---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_668_13 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RD_1LE1RD_---0RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0LD_1RE1LD_---0LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_668_14 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RG_0LD0LE_1RE1LA_---0LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0LG_0RD0RE_1LE1RA_---0RA_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_668_15 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1LE_1RA0LC_1LD0LG_0RA0RB_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_668_16 : ~halts (TM_from_str "1RB0RG_0LC0LB_1RD1LC_---0RE_1LF1RE_1RF1RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RB_1LD1RC_---0LE_1RF1LE_1LF1LA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_668_17 : ~halts (TM_from_str "1RB0RG_0LC1LE_0RA1RD_0LE1RC_1LF1RE_0RD0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RE_0LA1LD_0RE1LC_1RF1LE_0LD0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_668_18 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD1RG_1LE1RD_0LF0LE_0RA1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LB_1LD1LG_1RE1LD_0RF0RE_0LA1RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_668_19 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RC_0LD0LE_0LF1LA_0RG---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0LC_0RD0RE_0RF1RA_0LG---_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_668_20 : ~halts (TM_from_str "1RB0RG_1LC0LB_---1LD_1RE0LD_0RF0LE_1RF1RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_---1RD_1LE0RD_0LF0RE_1LF1LA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1111 *)
Lemma bec7_668_21 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD1LB_0RF0LE_0RA1RD_1RE1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD1RB_0LF0RE_0LA1LD_1LE1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_668_22 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0RE1RD_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_668_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF0LF_1LF0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF0RF_1RF0LB_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_668_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1LE1LG_1RF---_0RA0RB_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1RE1RG_1LF---_0LA0LB_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.
