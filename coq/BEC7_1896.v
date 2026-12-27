(* BEC7_1896.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1896) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1896_00 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RB_1LB---_1RG0LF_1LA0RG_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LB_1RB---_1LG0RF_1RA0LG_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1896_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LA0LF_0RF0RA_1RG---_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RA0RF_0LF0LA_1LG---_0LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1896_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_1RF1RF_1LB0RG_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_1LF1LF_1RB0LG_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1896_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LC_1RB1RF_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RC_1LB1LF_1RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1896_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_0RD0RF_1RE0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_0LD0LF_1LE0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1896_05 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1LE_1LA1RF_0LF0RE_1RG0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1RE_1RA1LF_0RF0LE_1LG0LE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1896_06 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LE_1RB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RE_1LB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1896_07 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_0LB0RG_1RB1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_0RB0LG_1LB1LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1896_08 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1LB0RG_0RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1RB0LG_0LC1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1896_09 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0LE_1LA0RB_0RF---_0RD---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD0RE_1RA0LB_0LF---_0LD---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1896_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_1RG1RE_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_1LG1LE_0RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1896_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RD1LA_0RB1RE_1LF1RG_1RB1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LD1RA_0LB1LE_1RF1LG_1LB1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1896_12 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD1LE_0RG1LA_1LF0RE_1RB0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD1RE_0LG1RA_1RF0LE_1LB0LD_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1896_13 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1LE_0LA---_1RF1LG_0LA0RF_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1896_14 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD1LG_0LE0RD_0LA1LA_---1RG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_1896_15 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD---_1LB0RE_0RF1RF_1LG1RF_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD---_1RB0LE_0LF1LF_1RG1LF_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1896_16 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_1RE1LC_1RA1LF_---1LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1896_17 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RD0LB_1RE1LD_0LF0RE_0RD0LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1896_18 : ~halts (TM_from_str "1RB0LB_1LC1RD_0RC1LA_1RB1RE_1LF---_1RC0LG_0LF0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=001 *)
Lemma bec7_1896_19 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RA_1LE0LD_0LF0LA_1RD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LA_1RE0RD_0RF0RA_1LD0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1896_20 : ~halts (TM_from_str "1RB0LC_0LC1LB_1RD0LB_1RE0RE_1RF0RD_1LF0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1896_21 : ~halts (TM_from_str "1RB0LC_0LC1LE_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1896_22 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1LF_1LE1RG_0LA1LD_1RB1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1896_23 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0LG_1RE1LA_1RF1LE_0LD0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1896_24 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LF_1RE0RD_1RG0LF_1LC0LA_1RA1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
