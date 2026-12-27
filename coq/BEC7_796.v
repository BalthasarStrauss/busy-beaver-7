(* BEC7_796.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 796) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_796_00 : ~halts (TM_from_str "1RB---_1LC1LG_0RD1LB_1LF1RE_1RF0RD_1RD0LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LD1RB_1RF1LE_1LF0LD_1LD0RG_0RA0RC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D B (@nil Sym) (@nil Sym) [1;0;1] [1;0;0] [1;1;1] [1;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_796_01 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LE1RD_0LF0LG_1RF0RD_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RE1LD_0RF0RG_1LF0LD_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_796_02 : ~halts (TM_from_str "1RB---_1RC0LE_0LC0RD_1LA1RG_1LF1LE_1RD0LC_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_796_03 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1LG0RG_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_796_04 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RG_1LE1RD_0RF0LE_0LD1RG_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LG_1RE1LD_0LF0RE_0RD1LG_0LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_796_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1RG1LE_0LC1LF_0LC0RA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_796_06 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RA_1RE0RG_1LF1RE_1LB0LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LA_1LE0LG_1RF1LE_1RB0RF_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_796_07 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1LA_1RD0LG_1LF0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_796_08 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LF_0LB0LE_1LF1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_796_09 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE1RC_1LA1LF_0LG0LD_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_796_10 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1LB0LG_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_796_11 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RA_0RC1LE_1LD0LE_1LE1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LA_0LC1RE_1RD0RE_1RE1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_796_12 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LF1LC_1RA0LE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RF1RC_1LA0RE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_796_13 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1LF0LE_0LF1LC_0LA0LE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1RF0RE_0RF1RC_0RA0RE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_796_14 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0RG_1LE1RE_0RB0LD_1LA1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0LG_1RE1LE_0LB0RD_1RA1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_796_15 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE---_1LA0RD_1RG0RF_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE---_1RA0LD_1LG0LF_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_796_16 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_---1RE_0RC0RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LF1RA_---1LE_0LC0LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_796_17 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RD1LB_1RB1LD_---0RF_1LA1RG_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1LD1RB_1LB1RD_---0LF_1RA1LG_1LF1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_796_18 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LD1LC_1LA1RF_---0RD_1RD0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_1RD1RC_1RA1LF_---0LD_1LD0LG_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_796_19 : ~halts (TM_from_str "1RB0LA_1LC1LF_---0LD_0RE1RG_1RF0RC_1RG1RD_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RF_---0RD_0LE1LG_1LF0LC_1LG1LD_1RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_796_20 : ~halts (TM_from_str "1RB0LB_0LC1LD_1RA0LB_1LA0RE_1RD1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RD_1LA0RB_1RA0LE_1LD1LF_1LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_796_21 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1LE_0LA0RD_1RD1LG_---1LE_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_796_22 : ~halts (TM_from_str "1RB0LB_0RC1RA_1LD1RD_1LE1RF_1RB0LE_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LA_1RD1LD_1RE1LF_1LB0RE_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_796_23 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RF_1LE0RE_1RB0LE_---1RA_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LG_1RD1LF_1RE0LE_1LB0RE_---1LA_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_796_24 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD1RA_1LE0RB_---1LF_1RD0LF_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LG_1LD1LA_1RE0LB_---1RF_1LD0RF_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
