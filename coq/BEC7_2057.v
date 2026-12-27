(* BEC7_2057.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2057) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2057_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB1RF_---0LG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB1LF_---0RG_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2057_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LC_---1RF_1RB0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RC_---1LF_1LB0LG_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2057_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_0RG1RF_1RB0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_0LG1LF_1LB0RD_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2057_03 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1LA_0LC0LF_1LD---_1RG0RF_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1RA_0RC0RF_1RD---_1LG0LF_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_2057_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1LE_1LA0RF_1LB---_1RB0RG_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1RE_1RA0LF_1RB---_1LB0LG_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2057_05 : ~halts (TM_from_str "1RB0LA_1LB1LC_0LD1RF_0RD1RE_1LA0RF_1RC0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0RD1LF_0LD1LE_1RA0LF_1LC0LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_2057_06 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_0RA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_2057_07 : ~halts (TM_from_str "1RB0LA_1LC0RB_0RF1RD_---0LE_0RC1LA_1RB1RG_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0LF1LD_---0RE_0LC1RA_1LB1LG_1LF1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_2057_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RE0RE_1RF1RG_0LC1LF_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LE0LE_1LF1LG_0RC1RF_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2057_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LF1LA_---1RE_0RC0RE_1RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RF1RA_---1LE_0LC0LE_1LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2057_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_---1RE_1RF0RE_0RB0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_---1LE_1LF0LE_0LB0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2057_11 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA1LC_1RG0RE_1LA1RF_1RE0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA1RC_1LG0LE_1RA1LF_1LE0LD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2057_12 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LD0LB_1RE1LD_1RF0RE_0LA0RE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2057_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_0RD---_0LE0RF_1LD1LG_0RA0RD_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2057_14 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0LC_1LE---_1LA1LE_1LC1RG_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD0RC_1RE---_1RA1RE_1RC1LG_1LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2057_15 : ~halts (TM_from_str "1RB0LB_1LC0LC_1RE0LD_1LB---_0LA1LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2057_16 : ~halts (TM_from_str "1RB0LB_1RC0RE_1RD0RG_1LB1RG_1LF1RE_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_1LD0LG_1RB1LG_1RF1LE_0RA0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2057_17 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD1LF_1LA1LE_---1RB_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2057_18 : ~halts (TM_from_str "1RB0LB_1RC1LG_0RD0RC_1LD0LE_1LB1LF_0RA1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2057_19 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RG_1LB1RC_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LG_1RB1LC_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2057_20 : ~halts (TM_from_str "1RB0LC_0RC1LE_1RD1LG_0LB0RD_1LF---_1RA0LD_1LC1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2057_21 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1LE_1RA---_1LF0RF_1LA1LF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2057_22 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_0RE1RD_1LF0RD_1LG---_0LE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2057_23 : ~halts (TM_from_str "1RB0LC_1LC1LA_1LD0LB_1RE---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2057_24 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LC_1RE0RD_0LB0RE_0LG0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
