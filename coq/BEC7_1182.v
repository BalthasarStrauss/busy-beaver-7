(* BEC7_1182.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1182) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1182_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RE1LE_0LC1LA_0LG0RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA1LE_0LC0LF_0RE1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1182_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_0LE1LD_1LF0LE_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1182_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1RA1LE_0LF0LC_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0LE_1RG0LF_0RB---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RC_0LF1LG_1LF0LA_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_1LF0RE_0LC1RD_1LA1LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1182_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_1RA0LE_1LG1LC_---0LD_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1182_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RG_1RA1LE_0LF0RB_1LC0LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_09 : ~halts (TM_from_str "1RB1LA_1RC0RC_0RD1RC_1RE0RG_1LF1RE_0LA0LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_0LD1LC_1LE0LG_1RF1LE_0RA0RF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_10 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RC_1RA0RE_1LF1RE_1LG0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LC_1LA0LE_1RF1LE_1RG0RF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1182_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA---_1LE0LD_1RF1LD_1RG0RF_1RA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1182_12 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_1LF0LE_0RD1LF_1LG---_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RG_1RE1RD_1LF0RE_0LF0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA0LG_1LE1LD_1RF0LE_0RF0RA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LC1RD_---1LE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RC1LD_---1RE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_15 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD---_1LB0LA_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD---_1RB0RA_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LA_1RE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RA_1LE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_17 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LE_0LA---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RE_0RA---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1182_18 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0RD_1RE1RD_0RF---_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0LD_1LE1LD_0LF---_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1182_19 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC1LA_1RG1RE_1LC0RF_0RE1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC1RA_1LG1LE_1RC0LF_0LE1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_20 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RC_1LE0RD_0LE0LA_---0RG_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD1LC_1RE0LD_0RE0RA_---0LG_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1182_21 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_0LE1LD_1LF---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1182_22 : ~halts (TM_from_str "1RB1LB_1LC0LA_0LA1LD_1RE1LG_1RF1LE_0LD0RF_---0LB") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1182_23 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD1RC_0RB0LD_0LD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD1LC_0LB0RD_0RD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1182_24 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1RC1RE_1LF0LG_1RC1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
