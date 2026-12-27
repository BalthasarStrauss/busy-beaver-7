(* BEC7_212.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 212) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_212_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_0RE1RG_1LF1RE_0LA0LF_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_0LE1LG_1RF1LE_0RA0RF_0LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_212_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD---_1LE1RD_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD---_1RE1LD_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_212_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RE_0LA---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LE_0RA---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_212_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RF_1LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LF_1RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_212_04 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RD_0RE1RD_0RF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LD_0LE1LD_0LF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_212_05 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RD_1LE1RD_---0RF_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LD_1RE1LD_---0LF_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_212_06 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD1RF_1RE---_0RF1RE_1LG0RE_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD1LF_1LE---_0LF1LE_1RG0LE_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_212_07 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD1RC_1LA---_1LF0RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD1LC_1RA---_1RF0LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_212_08 : ~halts (TM_from_str "1RB1LB_0LC---_0LA1LD_1LE1LC_1RF1LE_0RG0RF_1RC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_212_09 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RG0LD_0RE0RD_1LF1RD_0LB---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_1LG0RD_0LE0LD_1RF1LD_0RB---_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B C [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_212_10 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RA1LD_0LE---_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_212_11 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RF1RD_---1RE_0RC0RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LF1LD_---1LE_0LC0LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_212_12 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD1RC_1LA0LF_1RF0RE_0LG0LA_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_212_13 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD1RC_1LA0LF_1RF0RE_1RB0RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_212_14 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LC1LA_1LE0RE_1RF1RE_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_0RC1RA_1RE0LE_1LF1LE_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_212_15 : ~halts (TM_from_str "1RB1LC_0RC0LC_1RD1LE_1LE0RD_0LB1LF_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_212_16 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LE0LF_0LG1RA_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_212_17 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RB_0LE0LA_0LD1RF_1RB---_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LB_0RE0RA_0RD1LF_1LB---_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_212_18 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_0LE1LD_1RF0LE_0RF1RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_212_19 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0RF_1RE0LE_0LD1RB_1RC1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0LF_1LE0RE_0RD1LB_1LC1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_212_20 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LF_0LA1LE_0LG1RA_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_212_21 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RD_0LA1LE_0LG1RF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_212_22 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0RF_---1RB_1LB0LE_1RG0RF_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F G [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_212_23 : ~halts (TM_from_str "1RB1LD_0LC1RD_0LC1LA_0RE1RG_1RF---_0LD1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LD_0RC1RA_0LE1LG_1LF---_0RD1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_212_24 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG0RC_0LC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
