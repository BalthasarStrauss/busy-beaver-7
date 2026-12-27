(* BEC7_288.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 288) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_288_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1LD_1RF0RF_1LE0RG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1RD_1LF0LF_1RE0LG_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_288_01 : ~halts (TM_from_str "1RB---_1LC1RB_1RF0RD_1LE1RD_0LC0LE_0RB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LF0LD_1RE1LD_0RC0RE_0LB1LG_0LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_288_02 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1RE1RD_1LB0RD_0LB1LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LG_1LE1LD_1RB0LD_0RB1RE_0RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_288_03 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_0LB1LE_1LB1LC_0RC0RA_1LB0RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat G F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_288_04 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_1LE0LD_0RF0RD_0RG1RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_1RE0RD_0LF0LD_0LG1LF_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_288_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RE_0LB1LC_1RA1RF_1LE0LG_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_288_06 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RC_1LE0RG_0RF0LE_0LB1LD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LC_1RE0LG_0LF0RE_0RB1RD_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_288_07 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LG0LF_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_288_08 : ~halts (TM_from_str "1RB---_1RC1LC_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_288_09 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RD_1RG0LE_1LD0LF_1RA1LE_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LD_1LG0RE_1RD0RF_1LA1RE_0RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [0;1;1;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_288_10 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0RF1RB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LF1LB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_288_11 : ~halts (TM_from_str "1RB0LA_0LC---_1LA1LD_1RE0RF_1RG1RF_0RD0LC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RA1RD_1LE0LF_1LG1LF_0LD0RC_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_288_12 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LG1LD_1RD0RE_1LA1RE_1LC1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RG1RD_1LD0LE_1RA1LE_1RC1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_288_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LG0RD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_0RG0LD_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_288_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LE_0RG1RF_1LB0RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RE_0LG1LF_1RB0LD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_288_15 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1LE_1LA1RF_0LF0RF_1RG0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1RE_1RA1LF_0RF0LF_1LG0LE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_288_16 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LC_1RB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RC_1LB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_288_17 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LB_0LF0RF_0RG1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RB_0RF0LF_0LG1LA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_288_18 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RD_1LA1RE_1LD1RF_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LD_1RA1LE_1RD1LF_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_288_19 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1LE_1LA0RA_1LB---_1RB0RG_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1RE_1RA0LA_1RB---_1LB0LG_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_288_20 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0LE_1LA0RB_0RF1RA_0RD---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD0RE_1RA0LB_0LF1LA_0LD---_0RE0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_288_21 : ~halts (TM_from_str "1RB0LA_1LC---_1RF1LD_0LE0LA_0RC1LB_0LG0RF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_288_22 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC0RA_0RF1RG_1LC---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC0LA_0LF1LG_1RC---_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_288_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LG1LA_---1RE_1RF0RE_0RB0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RG1RA_---1LE_1LF0LE_0LB0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_288_24 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1LA1RF_1LC---_1RD0RG_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RF0RD_1RA1LF_1RC---_1LD0LG_0LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
