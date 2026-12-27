(* BEC7_1698.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1698) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1698_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1RG_1RA0RF_1RD0RF_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1LG_1LA0LF_1LD0LF_1RF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1698_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_1LB0LE_0LA0LF_0RC1RG_1LE1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1698_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RC_1RE0LE_1LA1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1698_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_0LD0LE_1RA1RC_1LE1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_0RD0RE_1LA1LC_1RE1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1698_04 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LG_1RE0RB_1LF1RE_1LC0LF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RG_1LE0LB_1RF1LE_1RC0RF_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1698_05 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_0LE0LF_1LD1LA_1RB0LG_1RG0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1698_06 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LF_0LB1LE_1RB1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1698_07 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1LG0LG_0RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1698_08 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LE_0RC0RG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC0LG_0LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1698_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_1LE0LD_0RE1RF_0RB1LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_1RE0RD_0LE1LF_0LB1RD_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1698_10 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RE_1LF1RE_0RC0LG_1LA1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0LE_1RF1LE_0LC0RG_1RA1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1698_11 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD1RC_1LE1RF_1LA0RA_---1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1698_12 : ~halts (TM_from_str "1RB0LA_0LC0RC_0LF1RD_1RE---_0RB0RE_1RB1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1698_13 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RD0RB_0RE1RD_1LF1RF_1LA1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1LD0LB_0LE1LD_1RF1LF_1RA1LC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=0101 *)
Lemma bec7_1698_14 : ~halts (TM_from_str "1RB0LA_0LC1RC_1RD1LA_1RE1RA_1LF0RF_1RC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LC_1LD1RA_1LE1LA_1RF0LF_1LC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [0;1;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1698_15 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0RG_1LE1RE_0RB0LD_1LA1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0LG_1RE1LE_0LB0RD_1RA1LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1698_16 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD---_1LE1RG_1RF0LE_0RD0RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD---_1RE1LG_1LF0RE_0LD0LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1698_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RD_1LA1LE_1RE1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LD_1RA1RE_1LE1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1698_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_0RG0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0LF_0LG0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1698_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_1LD0RF_1RE0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_1RD0LF_1LE0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1698_20 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LB_1RB0RF_1RG1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RB_1LB0LF_1LG1RB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_1698_21 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RB_1LD0LA_1LB1RF_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LB_1RD0RA_1RB1LF_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1698_22 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RE_1LA---_1LF1LD_1RB0RG_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD0LE_1RA---_1RF1RD_1LB0LG_1LE1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1698_23 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RD_0RE0RD_1LF1RA_1LA1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD1LD_0LE0LD_1RF1LA_1RA1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=11 *)
Lemma bec7_1698_24 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LA0RD_0RC0LE_0LF---_0RG1LD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RA0LD_0LC0RE_0RF---_0LG1RD_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.
