(* BEC7_719.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 719) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_719_00 : ~halts (TM_from_str "1RB---_1RC1RD_1RD1RA_1LE0RG_0LE0LF_1RA1RD_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1LD1LA_1RE0LG_0RE0RF_1LA1LD_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_719_01 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RG_1LE1LD_1RB0LC_0LA0RF_0LB1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_719_02 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LG1LC_1RC1RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RG1RC_1LC1LA_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_719_03 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_0RF1LE_1LD0LE_1LG0RC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_0LF1RE_1RD0RE_1RG0LC_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_719_04 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0RE0LD_0LC1RF_0RB---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0LE0RD_0RC1LF_0LB---_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_719_05 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RE_1LA0RG_1RF1RD_1RB1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LE_1RA0LG_1LF1LD_1LB1LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_719_06 : ~halts (TM_from_str "1RB0LA_0LC0RE_---1LD_1LA1RG_0RG0RF_1LA1LD_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_---1RD_1RA1LG_0LG0LF_1RA1RD_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_719_07 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0LC_1LE1LC_0RF1LB_1LA1RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G F [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_719_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RG_0RE0RA_1LF0RD_1LA1LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LG_0LE0LA_1RF0LD_1RA1RB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_719_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LG0RD_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_0RG0LD_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_719_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_0LD0RF_1LA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_0RD0LF_1RA1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_719_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_0RF1RF_1RB0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_0LF1LF_1LB0LD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_719_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RC_0RG0RF_1LA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LC_0LG0LF_1RA0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_719_13 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RE_1LA1LE_1LF---_1RB0RG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD0LE_1RA1RE_1RF---_1LB0LG_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_719_14 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD---_1LE0RF_1LA0LF_0RF1LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD---_1RE0LF_1RA0RF_0LF1RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_719_15 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0LC_1RE1LC_1RF0RE_1LA1RB_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_719_16 : ~halts (TM_from_str "1RB0LA_1LB1LC_1RD0LA_1LG0RE_---1RF_1RD0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_1LD0RA_1RG0LE_---1LF_1LD0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_719_17 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RE0LD_1LA1RG_1RA0RF_0RC0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_1LE0RD_1RA1LG_1LA0LF_0LC0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_719_18 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE1LE_1RF1RG_1LA1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE1RE_1LF1LG_1RA1LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_719_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1LA_1RF1RE_0RC0RE_---1RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1RA_1LF1LE_0LC0LE_---1LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_719_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LE1LA_---0RB_1RF1RG_0LC0RE_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RE1RA_---0LB_1LF1LG_0RC0LE_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_719_21 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LD0RC_0RA0LE_---1LF_1LG0LF_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_719_22 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_1RB1LA_1RF0RE_0RG0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_1LB1RA_1LF0LE_0LG0LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_719_23 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LF1LD_1LE1LC_1RC0LA_1RA1LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_719_24 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RE1RD_---0LA_1RG1RF_1RG1RC_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LE1LD_---0RA_1LG1LF_1LG1LC_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
