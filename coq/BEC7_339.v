(* BEC7_339.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 339) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_339_00 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_1RF0LE_0LF1LG_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_339_01 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1RF0LF_0LG1LF_1LB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_339_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LF_0LB1LE_0RE1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_339_03 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RC_0LE0LD_0RF0LG_1RG0RG_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LC_0RE0RD_0LF0RG_1LG0LG_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_339_04 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RF_0RA1LE_0LD0LE_1LC0RG_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LF_0LA1RE_0RD0RE_1RC0LG_0RD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_339_05 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RC_1LE0LD_0RF1RC_0RG1RE_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LC_1RE0RD_0LF1LC_0LG1LE_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_339_06 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LE_0RC1RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_0LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_339_07 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RF_0RA1LE_0LF0LE_0RG1LE_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LF_0LA1RE_0RF0RE_0LG1RE_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_339_08 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LD0RB_0LE0RG_1LF---_1LA0LG_0RD0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_339_09 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RE_1LA0LG_---1RF_1RB0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1LE_1RA0RG_---1LF_1LB0LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_339_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_0RE1RG_---1LF_1LA0RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_0LE1LG_---1RF_1RA0LA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_339_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_1RF0LC_1LB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_1LF0RC_1RB0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_339_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LG_---1RF_1LB0RD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RG_---1LF_1RB0LD_0LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_339_13 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1LE_1LA1RF_0RD---_1RE0RG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1RE_1RA1LF_0LD---_1LE0LG_0RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_339_14 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RG_---0RF_1RC0RG_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LG_---0LF_1LC0LG_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_339_15 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RA_1RB0RF_1RG---_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LA_1LB0LF_1LG---_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_339_16 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LD_0LF0RF_0RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RD_0RF0LF_0LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_339_17 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0RE_1LA1RD_---0RF_1LC1RE_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0LE_1RA1LD_---0LF_1RC1LE_1RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_339_18 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RE_1RB1RF_1LB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LE_1LB1LF_1RB0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_339_19 : ~halts (TM_from_str "1RB0LA_1LB0RC_1LE0LD_1LA1RD_0LF---_1LD0RG_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0LC_1RE0RD_1RA1LD_0RF---_1RD0LG_1LF1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_339_20 : ~halts (TM_from_str "1RB0LA_1LC---_1RC1LD_0RE0LG_1RF1RE_1LG0RC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LC1RD_0LE0RG_1LF1LE_1RG0LC_0LF1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_339_21 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC0RA_0RF1RE_1RG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC0LA_0LF1LE_1LG---_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_339_22 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LA1LA_0RF1RE_1RF1RG_0RC1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RA1RA_0LF1LE_1LF1LG_0LC1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_339_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1LA_0RB1RE_1RF0RG_1RB1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1RA_0LB1LE_1LF0LG_1LB1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_339_24 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LD1LA_1RF0RE_0RB---_1LG0RF_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1RD1RA_1LF0LE_0LB---_1RG0LF_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.
