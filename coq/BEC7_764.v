(* BEC7_764.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 764) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_764_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RC_1LE0LD_0RF0RG_1RB1RE_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LC_1RE0RD_0LF0LG_1LB1LE_1LA1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_764_01 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_0LE1LD_1LA1LF_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_764_02 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RG_0LF0LE_1LD1LF_0LG1LF_1RA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_764_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RE_0LB1LC_1RA1RF_0LG0LG_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_764_04 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RC_1LE0RG_1LF---_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LC_1RE0LG_1RF---_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_764_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LD0LE_1RA1RC_---1RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RD0RE_1LA1LC_---1LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_764_06 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE1RD_1LB0LE_0RB1RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE1LD_1RB0RE_0LB1LD_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_764_07 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LG0LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_764_08 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA1LF_1RG1RG_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_764_09 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0LA_1LA0LG_1LF1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_764_10 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1RF_1LA0LG_1LF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_764_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RG1RE_1LF0LE_1LB0LG_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_764_12 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB0RE_1LF1LF_1LG1RG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_764_13 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LB0LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_764_14 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RG_0RE1RD_1LF0RD_0LF0LG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD1LG_0LE1LD_1RF0LD_0RF0RG_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_764_15 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0RA0LF_1LB0LG_0LE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_764_16 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RF_0RA1LE_0LD0LE_0RG---_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LF_0LA1RE_0RD0RE_0LG---_0RD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_764_17 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LE_1RG1LE_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LG1RE_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_764_18 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RB_0LE0RB_1LF0RE_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_0LD1LB_0RE0LB_1RF0LE_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_764_19 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1RB0LE_0LD1LC_1RC1RA_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LG_1LB0RE_0RD1RC_1LC1LA_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_764_20 : ~halts (TM_from_str "1RB---_1RC1RG_1LC1RD_0RB1RE_1LF0LF_1LD1LE_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_764_21 : ~halts (TM_from_str "1RB0LA_0LC1LD_1LG0LD_1LE0RF_1RD1LG_1RC1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RD_1RG0RD_1RE0LF_1LD1RG_1LC1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_764_22 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RE_1LA0LG_---1RF_1RB0RG_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1LE_1RA0RG_---1LF_1LB0LG_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_764_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_1LB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_1RB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_764_24 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RG_1RB0RF_1RG0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LG_1LB0LF_1LG0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
