(* BEC7_1062.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1062) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1062_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RG1RA_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LG1LA_0RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1062_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1RG_1RA0RF_1RD0RE_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1LG_1LA0LF_1LD0LE_1RF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1062_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RD_1LB0RD_1LA1LF_1RG0LC_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1062_03 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_0LE1LE_0RA1LC_1LB1LF_0RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1062_04 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RC_0LD0LE_1RA1LF_1RG0LE_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LC_0RD0RE_1LA1RF_1LG0RE_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1062_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RG---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LG---_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1062_06 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RE_0LF1RE_0RB1RF_1LG1RF_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LE_0RF1LE_0LB1LF_1RG1LF_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1062_07 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RG_0LF1LE_1LD0RF_0LG1LF_1RA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1062_08 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0LA1LE_0LF0RD_0RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1062_09 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RC_1RE0RC_0LE1LF_1RA0LG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1LD1LC_1LE0LC_0RE1RF_1LA0RG_0RF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1062_10 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RD_0LE0RB_1LF1RB_0RG0LF_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LD_0RE0LB_1RF1LB_0LG0RF_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1062_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_0LD0LE_1RG1RF_0RC1LB_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_0RD0RE_1LG1LF_0LC1RB_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1062_12 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1RF1LE_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1062_13 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LG1RF_1LG0LB_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1062_14 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1RE0LE_0LF0LG_1LA1LG_0LE0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1062_15 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1LE0LG_1RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1062_16 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0LG1RA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0RG1LA_0RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1062_17 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RA_1LE0LD_1RF0LE_0RG0RB_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LA_1RE0RD_1LF0RE_0LG0LB_1LG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1062_18 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LE_0LF1LC_1LF0LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1062_19 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_---1LA_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_---1RA_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1062_20 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD1RF_1LE0RA_0LE0LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD1LF_1RE0LA_0RE0RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E A [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1062_21 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0LE_0LE---_0RA1LA_1RG0RF_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0RE_0RE---_0LA1RA_1LG0LF_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1062_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RF_1RE---_0LC1LA_1LE1RG_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LF_1LE---_0RC1RA_1RE1LG_0LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1062_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_---0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0LF_---0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1062_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LE_1RF0RD_0RG---_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RE_1LF0LD_0LG---_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
