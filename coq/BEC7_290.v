(* BEC7_290.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 290) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_290_00 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1LD_0LB1LG_1RF1LE_0RA0RF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_290_01 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_0RE1LF_0LF1LG_1RA0RA_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_290_02 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_290_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE0LG_1LA0RC_0RB1RA_---0RC") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_290_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_0LE1LB_1LA1LE_0RB1RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_290_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RB1LC_---1RA_1RG1LF_1LE1LA_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_290_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1RC1RD_0LA1LC_1RG1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_1LC1LD_0RA1RC_1LG1LA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_290_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RC_1LA0LD_0RF1LD_1RG---_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LC_1RA0RD_0LF1RD_1LG---_0LE0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=0011 *)
Lemma bec7_290_08 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD0RG_1LA0RF_0LA1RD_---0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_1LD0LG_1RA0LF_0RA1LD_---0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G A E [1] [0] [0;0;1;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_290_09 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_290_10 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD1RF_1LA0RC_0LA1LD_1RD1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RC_1LD1LF_1RA0LC_0RA1RD_1LD1LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_290_11 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RC_0LD0LE_1RF1LE_---1RG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LC_0RD0RE_1LF1RE_---1LG_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_290_12 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LA1RA_0LA1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RA1LA_0RA1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_290_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RF_1LA0RC_0LA1LD_0LB---_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LF_1RA0LC_0RA1RD_0RB---_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_290_14 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA1LD_0LE1LB_0LF---_1LA0LF_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_290_15 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RB1LD_1LE---_1RF1LC_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=2 qL=- d1=11 *)
Lemma bec7_290_16 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LC0LD_0LE0LG_1LF1RF_1RA1LA_---1LD") c0.
Proof. solve_becpos7_vm 1000%N 2%nat A B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_290_17 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LG_0RE0RC_1LF---_1LA0LA_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RG_0LE0LC_1RF---_1RA0RA_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_290_18 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RB_1LE1LE_1LA0LD_1LC1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_290_19 : ~halts (TM_from_str "1RB0LF_1LC---_0RE1LD_1LC0LD_1RF1RE_1LC0RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0LE1RD_1RC0RD_1LF1LE_1RC0LG_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_290_20 : ~halts (TM_from_str "1RB0LF_1LC---_1RF0RD_1LE1RD_0LC0LE_0RG1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LF0LD_1RE1LD_0RC0RE_0LG1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_290_21 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LF1RD_0RB1RE_1RF---_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0RF1LD_0LB1LE_1LF---_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_290_22 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0LD_0LC1RB_1RC1RF_1RA0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0RD_0RC1LB_1LC1LF_1LA0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_290_23 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LC1RD_0LA0RE_1LA1RG_1RA0RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0RC1LD_0RA0LE_1RA1LG_1LA0LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_290_24 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1RG_1LF1RE_0RD0LG_0LA1LD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0RD1LG_1RF1LE_0LD0RG_0RA1RD_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.
