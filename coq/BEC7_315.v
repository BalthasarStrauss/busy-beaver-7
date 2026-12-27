(* BEC7_315.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 315) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_315_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RE1RD_1LF0RG_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LE1LD_1RF0LG_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_315_01 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RC_1RE---_0LF0RC_0LC0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_315_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1RA0LF_1RD0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_315_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1RA0LF_1RD1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_315_04 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0RF_---0LA_1LB0LE_0RG0RC_0LA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_315_05 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RD_---1RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LD_---1LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_315_06 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RD_1RE1RD_1LF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LD_1LE1LD_1RF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_315_07 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RD_0RE1RD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LD_0LE1LD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_315_08 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD---_1LE0RD_0LE0LA_0RG0LB_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD---_1RE0LD_0RE0RA_0LG0RB_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_315_09 : ~halts (TM_from_str "1RB1LB_0RC1LG_1LD1RC_0RE0LD_0LC1RF_0RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_1RD1LC_0LE0RD_0RC1LF_0LG---_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_315_10 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA0LE_0LB0LA_1RF0LE_0RF0RG_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_315_11 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RC_0LE1LD_1RB0LA_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_315_12 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD1LE_1LE0RD_0LF1LE_1RC1LA_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_315_13 : ~halts (TM_from_str "1RB1LB_1RC1LB_1RD1RF_1LE0RD_0LE0LA_---0RG_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_1LD1LF_1RE0LD_0RE0RA_---0LG_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_315_14 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0RE1LF_---0LF_1LG0LE_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_315_15 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1RE_1RA1RF_---1RC_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD1LE_1LA1LF_---1LC_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_315_16 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LC_0RF1RE_1LF0RG_1RB1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RC_0LF1LE_1RF0LG_1LB1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_315_17 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1LF_1RE---_0LF1LE_1RG0LE_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_315_18 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RE0LD_0LC1LB_0RB1RF_1RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LE0RD_0RC1RB_0LB1LF_1LB1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_315_19 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_315_20 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LF_1LE0RG_0LA1LE_1LC1LA_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_315_21 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LA1LD_0RA1RF_1LB1LE_---0RG_0RF0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_315_22 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RE0RF_1LC1RD_1RE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_1LE0LF_1RC1LD_1LE0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_315_23 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD1RE_1LA1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LD_0LD1LE_1RA1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_315_24 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD0LG_1LE0LA_1RF1LE_0RB0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
