(* BEC7_1851.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1851) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1851_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_1RB0RG_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_1LB0LG_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1851_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF0LF_1RB1RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF0RF_1LB1LF_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1851_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF0RC_---1LD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF0LC_---1RD_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_1851_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RE0LD_0LC1LG_1RF1RC_0RA1RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1LE0RD_0RC1RG_1LF1LC_0LA1LA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1851_04 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LE0RD_0RF1LE_1LA---_0RC1RG_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RE0LD_0LF1RE_1RA---_0LC1LG_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1851_05 : ~halts (TM_from_str "1RB0LA_1LC1RB_0RD0LC_1RE0RF_1LA0RD_0RG1RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LB_0LD0RC_1LE0LF_1RA0LD_0LG1LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1851_06 : ~halts (TM_from_str "1RB0LA_1LC1RF_---1LD_1RE0LA_1RG0RB_1RE0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LF_---1RD_1LE0RA_1LG0LB_1LE0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1851_07 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LA0RD_1RF0LE_1RF0RC_0RB1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_1RA0LD_1LF0RE_1LF0LC_0LB1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1851_08 : ~halts (TM_from_str "1RB0LA_1RC0LG_1RD1LC_0LE0RD_0RC1LF_0RA1LB_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1851_09 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD0RC_0LE0RB_0LF---_0RG1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1851_10 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RA_1LE1RD_0RF0LE_0LD1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LA_1RE1LD_0LF0RE_0RD1RB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1851_11 : ~halts (TM_from_str "1RB0LA_1RC1LA_1LB1RD_---1LE_0LB0LF_1RG0RF_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RA_1RB1LD_---1RE_0RB0RF_1LG0LF_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1851_12 : ~halts (TM_from_str "1RB0LA_1RC1LE_1RD0RC_0LB0RG_1RA1RF_0LA1LF_---0RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1851_13 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1LF_1LE0RF_0LE0LA_0RD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_1RD1RF_1RE0LF_0RE0RA_0LD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E A [1] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1851_14 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0LC_1LE---_1LA0RA_1LC1RG_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD0RC_1RE---_1RA0LA_1RC1LG_1LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1851_15 : ~halts (TM_from_str "1RB0LB_1LC0LD_1RF1LA_---1LE_1LF0LD_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1851_16 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LF1LD_1LE1LC_1LC0LA_1RA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1851_17 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1851_18 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LA1LF_0RB1RA_0LG---_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1851_19 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LA1LD_1LA0RE_1RD1RF_0LB0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RA1RD_1RA0LE_1LD1LF_0RB0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1851_20 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RF_1LE0RG_1RB0LE_0RD1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LF_1RE0LG_1LB0RE_0LD1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1851_21 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LG_1RE1LA_1RF1LE_0LD0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1851_22 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0RC_1LE1RC_0LF---_1LA0LE_0RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD0LC_1RE1LC_0RF---_1RA0RE_0LG1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1851_23 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_1RE1LF_0RE0RB_1RG---_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1851_24 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RE0RB_0RB0RG_1LF0RE_0LF0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1LE0LB_0LB0LG_1RF0LE_0RF0RA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
