(* BEC7_352.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 352) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_352_00 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LF0LD_1LE0LB_1LC---_1RG0LC_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_352_01 : ~halts (TM_from_str "1RB1RA_1RC0RA_1RD1RF_1LE1RG_1RD0LF_0RB0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1LD1LF_1RE1LG_1LD0RF_0LB0RE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_352_02 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD0RC_0LD0LE_---0LF_1RG1LF_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LD_1RD0LC_0RD0RE_---0RF_1LG1RF_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_352_03 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LC_0RA1LC_1RG1RF_0LB---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0RC_0LA1RC_1LG1LF_0RB---_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_352_04 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_352_05 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RE1LA_---0LB_1RF1LE_0LG0RF_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_352_06 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1RE1LG_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LC_0LD---_1LE1RG_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_352_07 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_0RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_352_08 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD0RB_1RE---_1LF0LB_1RA0LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_352_09 : ~halts (TM_from_str "1RB1RC_1LA0RE_---1LD_1RE1RD_1LF0RD_1RA0LG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_---1RD_1LE1LD_1RF0LD_1LA0RG_0RF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_352_10 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LE_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RE_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_352_11 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RA1LC_1RE0RG_0RF---_1LB1RF_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RB_1LA1RC_1LE0LG_0LF---_1RB1LF_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_352_12 : ~halts (TM_from_str "1RB1RD_0LC1RA_1LD1LC_0LE1LG_1RF1LE_0RA0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_352_13 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1LF_1RE0LC_1LF1RA_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0RD1RF_1LE0RC_1RF1LA_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_352_14 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1LG_1RE0LC_1LF1RA_1RG1RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0RD1RG_1LE0RC_1RF1LA_1LG1LF_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_352_15 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LG1RA_1LE0LC_---0LA_0RB1RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RG1LA_1RE0RC_---0RA_0LB1LF_0RC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_352_16 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA0RE_0RF0LB_0LC0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA0LE_0LF0RB_0RC0LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_352_17 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LC_0RA1LE_1LC0LF_0RF0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0RC_0LA1RE_1RC0RF_0LF0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_352_18 : ~halts (TM_from_str "1RB1RD_1RC---_1RD1RF_1LE1RA_0LE0LA_1LE0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1LD1LF_1RE1LA_0RE0RA_1RE0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_352_19 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RF_1LA1LD_1LB1LE_0RG1RB_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_352_20 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RB_1RF0LE_0LD1LC_1LC1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LB_1LF0RE_0RD1RC_1RC1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_352_21 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LA1LF_---0RG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_352_22 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1RB1LF_---0RD_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_352_23 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_1LC1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_1RC1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_352_24 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RD1LD_1RA0LC_0RF1LF_1LA0LF_0RB---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
