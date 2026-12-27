(* BEC7_1874.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1874) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1874_00 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RC_0RE0LD_0LF1RG_1LD0RA_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LC_0LE0RD_0RF1LG_1RD0LA_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1874_01 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1RB0LE_0LD1LC_0LG1RA_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LG_1LB0RE_0RD1RC_0RG1LA_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1874_02 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RD_0RG1LE_0LF0LE_0RA1LC_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LD_0LG1RE_0RF0RE_0LA1RC_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1874_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_---1LA_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_---1RA_1LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1874_04 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LD_1LE1LC_1LF1RC_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1874_05 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LE_1LE0RC_0RB0LF_0LE1LD_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RE_1RE0LC_0LB0RF_0RE1RD_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1874_06 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RE1LA_1RF1RB_0RG0RF_0LA0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F G [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1874_07 : ~halts (TM_from_str "1RB0LA_0LC---_1LD0RB_1RE0RF_1LG1RF_0RD0LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RD0LB_1LE0LF_1RG1LF_0LD0RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1874_08 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LF1LD_1LA1RG_0RG0RC_1RB---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RF1RD_1RA1LG_0LG0LC_1LB---_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1874_09 : ~halts (TM_from_str "1RB0LA_0LC1LC_0RD1RC_1LE1RF_1LA0RA_---1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RC_0LD1LC_1RE1LF_1RA0LA_---1LG_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1874_10 : ~halts (TM_from_str "1RB0LA_0LC1RE_0RG0LD_1LE---_0RF1RB_1LG0RC_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LE_0LG0RD_1RE---_0LF1LB_1RG0LC_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1874_11 : ~halts (TM_from_str "1RB0LA_0LC1RE_1RF1LD_1RB0RG_0RF---_1LC1RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LE_1LF1RD_1LB0LG_0LF---_1RC1LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1874_12 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RD_1LA1LE_1RF0RE_0RG1RE_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LD_1RA1RE_1LF0LE_0LG1LE_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1874_13 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RE_1LA0LE_1RA1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1LE_1RA0RE_1LA1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1874_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_0LE0RF_1LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_0RE0LF_1RA0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1874_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LF_---0RD_0LG0RA_1RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RF_---0LD_0RG0LA_1LG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1874_16 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD0LG_0RD1RE_1RF1RE_1LG0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD0RG_0LD1LE_1LF1LE_1RG0LD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1874_17 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC0RA_0RF0LA_1RG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC0LA_0LF0RA_1LG---_1RE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1874_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1RF0RC_1RB1RF_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1LF0LC_1LB1LF_1RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1874_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RF1RE_1LF0RG_1RB1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LF1LE_1RF0LG_1LB1LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1874_20 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LD1RC_0RB0LD_1LD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RD1LC_0LB0RD_1RD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1874_21 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RD_0LE0RC_0RA0LF_1LD0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=111 *)
Lemma bec7_1874_22 : ~halts (TM_from_str "1RB0LA_1RC1RB_0RD0RG_1LE1RB_1LF---_1RD1LA_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_0LD0LG_1RE1LB_1RF---_1LD1RA_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B A A [1] [0] [1;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1874_23 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD0RA_1LE1RD_0LF0LE_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD0LA_1RE1LD_0RF0RE_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1874_24 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RD1LB_1RB0RE_1RC0RD_0RG0LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
