(* BEC7_536.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 536) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_536_00 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA1RD_---0RF_1LA0RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA1LD_---0LF_1RA0LF_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_536_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0RA_---1LF_1RF1RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0LA_---1RF_1LF1LG_0RE0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_536_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0RA_---1LF_1RF1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0LA_---1RF_1LF1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_536_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_0RB0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0LF_0LB0LG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_536_04 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RD_1RF0RE_1LF0RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LD_1LF0LE_1RF0LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_536_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA---_1RB0RF_0RG---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA---_1LB0LF_0LG---_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_536_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RC1LA_0RF1RE_1LF0RG_1RB1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LC1RA_0LF1LE_1RF0LG_1LB1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_536_07 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA0LC_0RD0RE_1RF1RG_0LA1LD_0RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat C D D [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_536_08 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LD1RC_1LE1LA_1RF---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_536_09 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LG0RD_1RE1LD_0RF0RE_1LA1RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_536_10 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LF1LD_1RE1LD_0RC0RE_0LG1RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_536_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0LD_0LC0RF_0RD---_1LA1RF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LE0RD_0RC0LF_0LD---_1RA1LF_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_536_12 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LE1RD_1LA1RD_0LF---_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_536_13 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD0RC_1LD0LE_1LB1LF_0RA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_536_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_1RE1LD_0RB0RE_1LB0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_536_15 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_0LE0LG_1RF0LE_0RF0RB_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_536_16 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LD_1RF0LE_0LD1LE_0RG---_0RG1RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_536_17 : ~halts (TM_from_str "1RB0LC_1LC1LA_1LD0LB_1LE---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_536_18 : ~halts (TM_from_str "1RB0LD_0LB1RC_0LD1RA_0LG1LE_1LA0RF_1RE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_0RD1LA_0RG1RE_1RA0LF_1LE1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_536_19 : ~halts (TM_from_str "1RB0LD_0LC1LB_0RE0LD_1RE1LG_0LF0RE_1RD1LB_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_536_20 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LD1LC_1RE1LG_---1RF_1RB0RF_0RG0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_536_21 : ~halts (TM_from_str "1RB0LD_0RC1LA_0LD1RE_1LB0LG_1LC1RF_0RE0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RA_0RD1LE_1RB0RG_1RC1LF_0LE0LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_536_22 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD---_0RE1RA_1LF0RD_0LF0LG_1RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD---_0LE1LA_1RF0LD_0RF0RG_1LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_536_23 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RF1RA_---1LE_1LB0LA_0LD1RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_536_24 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LE1LD_0LB---_1RF1LE_0RG0RF_0LA0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
