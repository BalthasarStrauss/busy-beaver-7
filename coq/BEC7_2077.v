(* BEC7_2077.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2077) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2077_00 : ~halts (TM_from_str "1RB---_1LC1RA_0RA1LD_1RD0RE_1LF0RE_0LF1LG_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LA1RD_1LD0LE_1RF0LE_0RF1RG_1LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2077_01 : ~halts (TM_from_str "1RB---_1LC1RA_1RG1RD_1LE0RD_0LE0LF_1RC1LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LG1LD_1RE0LD_0RE0RF_1LC1RE_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2077_02 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB0LE_1RF1RF_1RG1LG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB0RE_1LF1LF_1LG1RG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2077_03 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1LF0RF_1RA0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1RF0LF_1LA0LG_0RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2077_04 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RG_1LA1RF_0RD---_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LG_1RA1LF_0LD---_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2077_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RG_1RF0RF_0LD1RF_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LG_1LF0LF_0RD1LF_1LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2077_06 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0RE0RC_0RA1LF_1LG1RA_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0LE0LC_0LA1RF_1RG1LA_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_2077_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LF1LD_1LA1LD_0RC0RE_1LB0LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_2077_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LG0LD_0LE1LE_1LA1LD_0RB0RF_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_2077_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LE1RD_0RC1RD_0LF0RB_0RA0LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE1LD_0LC1LD_0RF0LB_0LA0RE_---0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2077_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LD_1LE1RD_1RF0LE_0LG1LB_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RD_1RE1LD_1LF0RE_0RG1RB_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2077_11 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RC_1LE0RG_1LF1RB_1RD0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD1LC_1RE0LG_1RF1LB_1LD0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_2077_12 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RA_1LE1RB_0LA0LF_1LG0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LA_1RE1LB_0RA0RF_1RG0RF_0RD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2077_13 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RF_1LE0LD_1LB1LE_0RC1RG_1RA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_2077_14 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RC_0RE0LD_1RF1RA_0LB0RA_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LC_0LE0RD_1LF1LA_0RB0LA_1LC0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2077_15 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0LE_1LF1LC_0LD0RA_1RG1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2077_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD0LE_0RG0LF_1LE1RE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD0RE_0LG0RF_1RE1LE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_2077_17 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LF_1LE0LE_0RF0LD_0RG1RA_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RF_1RE0RE_0LF0RD_0LG1LA_1LF1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2077_18 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_1LA0LD_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_1RA0RD_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2077_19 : ~halts (TM_from_str "1RB0LA_0LC---_0LG1LD_1RE0RF_1LG1RF_0RD0RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0RG1RD_1LE0LF_1RG1LF_0LD0LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2077_20 : ~halts (TM_from_str "1RB0LA_0LC0LD_1RG0RD_1LE0RF_1LA1RE_1RC1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RD_1LG0LD_1RE0LF_1RA1LE_1LC1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2077_21 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA1RC_1RF0LE_0RB0LD_1RE1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA1LC_1LF0RE_0LB0RD_1LE1LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2077_22 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RB_0LE---_1LA0RD_1RD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LB_0RE---_1RA0LD_1LD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2077_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RD_1LA1LE_1RF0RA_---1RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LD_1RA1RE_1LF0LA_---1LG_0RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2077_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA1RG_1RF0LE_0RD0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA1LG_1LF0RE_0LD0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
