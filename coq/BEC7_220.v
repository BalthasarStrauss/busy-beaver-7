(* BEC7_220.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 220) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_220_00 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0LE_0LG1LC_1RF1LE_0RC0RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_220_01 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RF0LE_0LD1LC_0LA1RB_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LG_1LF0RE_0RD1RC_0RA1LB_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_220_02 : ~halts (TM_from_str "1RB0LA_0LC0LE_1RC0RD_1LB1RD_1RE0RF_1RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RE_1LC0LD_1RB1LD_1LE0LF_1LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_220_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RG1LA_1RE0RD_1RF1RC_1RB1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_0LG1RA_1LE0LD_1LF1LC_1LB1LE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_220_04 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RB0RD_1LE1LC_1LA1RE_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LB0LD_1RE1RC_1RA1LE_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_220_05 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RB_0LD1LA_1RF0RE_1RG1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LB_0RD1RA_1LF0LE_1LG1LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_220_06 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RD_1LA1RE_1RB0RF_---0RA_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LD_1RA1LE_1LB0LF_---0LA_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_220_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LA0RA_0RF1RG_1RE---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RA0LA_0LF1LG_1LE---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_220_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_0LF0RG_---1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_0RF0LG_---1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_220_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LB0RF_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RB0LF_0LA0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_220_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_0LG0RD_---1LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_0RG0LD_---1RG_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_220_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LF_1RF0RD_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RF_1LF0LD_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_220_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RF_0LG0RD_---1LA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LF_0RG0LD_---1RA_0LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_220_13 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RC_1LA0RD_0LF0RF_0RG1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD1LC_1RA0LD_0RF0LF_0LG1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_220_14 : ~halts (TM_from_str "1RB0LA_1LC0RC_1LE0LD_1LA1RF_0LF---_1RD0RG_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1RE0RD_1RA1LF_0RF---_1LD0LG_0LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_220_15 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_---1RE_1RF0RE_1RG0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_---1LE_1LF0LE_1LG0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_220_16 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_0LF0RC_1RB1RG_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_0RF0LC_1LB1LG_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_220_17 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RF0LD_0RE0LC_1LA1RE_1RC0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0LF0RD_0LE0RC_1RA1LE_1LC0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_220_18 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RG1RD_0RF0LE_1LF1LA_0RG---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1LG1LD_0LF0RE_1RF1RA_0LG---_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_220_19 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RB1LD_0RE0LG_1RF1RE_1LG0RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0LB1RD_0LE0RG_1LF1LE_1RG0LC_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_220_20 : ~halts (TM_from_str "1RB0LA_1LC1RA_1RD1LB_1LE0RD_0LF1LG_0RC1LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_220_21 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RD0LC_1LA1RD_0RF0RB_1RG---_1RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LD0RC_1RA1LD_0LF0LB_1LG---_1LG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_220_22 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LE1LD_1LA1RD_1RF---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_220_23 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LG1LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_220_24 : ~halts (TM_from_str "1RB0LB_0RC---_1RD1RE_0LE0RD_0LA1LF_1RE1LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
