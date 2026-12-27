(* BEC7_2078.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2078) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2078_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA1RE_0RD1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA1LE_0LD1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2078_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LB1RF_---0LG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RB1LF_---0RG_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2078_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RF_---0LD_1RG0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LF_---0RD_1LG0LA_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2078_03 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD0RE_0LC0LG_0LF---_1LA1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD0LE_0RC0RG_0RF---_1RA1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2078_04 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LE_0RG1RF_1RB0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RE_0LG1LF_1LB0LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_2078_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_0LF1RF_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_0RF1LF_0LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=11 *)
Lemma bec7_2078_06 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LF1RD_0RE0LC_0RB---_0LD1LA_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RF1LD_0LE0RC_0LB---_0RD1RA_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2078_07 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RD0LD_0RE0RF_1LF---_1LA1RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RB_1LD0RD_0LE0LF_1RF---_1RA1LG_1LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2078_08 : ~halts (TM_from_str "1RB0LA_1LC1RB_0RF1LD_0RE0LG_1RF1RE_1LG0RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LB_0LF1RD_0LE0RG_1LF1LE_1RG0LC_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_2078_09 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD---_1LA1RF_0LC0LB_1RD0RG_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD---_1RA1LF_0RC0RB_1LD0LG_1RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2078_10 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LG0LD_1RE1LD_0RF0RE_1LA1RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_2078_11 : ~halts (TM_from_str "1RB0LB_0RC1RD_0RD---_1RE0RA_1LF0RD_0RB1LG_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LD_0LD---_1LE0LA_1RF0LD_0LB1RG_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_2078_12 : ~halts (TM_from_str "1RB0LB_1LC0LB_0RD1LB_1RE1RD_1LC0RF_0RA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RB_0LD1RB_1LE1LD_1RC0LF_0LA1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2078_13 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RD0LC_1RE0RF_1LA1RC_1LG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_0LD0RC_1LE0LF_1RA1LC_1RG---_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2078_14 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD1LC_0LE0RD_1RC1LA_1LG1LB_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2078_15 : ~halts (TM_from_str "1RB0LB_1RC1RD_1RD---_1RE0RA_1LF0RD_0RB1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LD_1LD---_1LE0LA_1RF0LD_0LB1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2078_16 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LD0RB_0LE0RG_1LF---_1LA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_2078_17 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LF_1LA0LA_---0RF_0RG1RA_1LC0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2078_18 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RF_1RF1RC_1LA1RG_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LF_1LF1LC_1RA1LG_1LF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2078_19 : ~halts (TM_from_str "1RB0LC_1LC---_1RG0LD_1LE1LC_0LF0RE_1RG1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2078_20 : ~halts (TM_from_str "1RB0LC_1LC1LA_0LD1LC_1RE1LD_0RF0RE_1LB1RG_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_2078_21 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RE0RB_0RB0RG_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0LE0LB_0LB0LG_1RF1LE_0RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2078_22 : ~halts (TM_from_str "1RB0LD_1LC0LB_0RF0RA_1RE0RG_1LB1RE_0RD1RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RB_0LF0LA_1LE0LG_1RB1LE_0LD1LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2078_23 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_1LF0RD_1RC0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2078_24 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1RB0LA_0RG1RF_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1LB0RA_0LG1LF_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
