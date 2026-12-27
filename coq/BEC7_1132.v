(* BEC7_1132.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1132) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1132_00 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_0RE1RE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_0LE1LE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1132_01 : ~halts (TM_from_str "1RB0LA_0LB0RC_1RD---_1LE1RG_1LF0LF_1LA1RF_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1LD---_1RE1LG_1RF0RF_1RA1LF_0LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1132_02 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RE_1RF1RE_0RC0LG_1LA1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0LE_1LF1LE_0LC0RG_1RA1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_1132_03 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE1RF_1RB1RD_0RG---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE1LF_1LB1LD_0LG---_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1132_04 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LF1LD_1RB0RG_0RF---_1LC1RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LE_1RF1RD_1LB0LG_0LF---_1RC1LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1132_05 : ~halts (TM_from_str "1RB0LA_0RC0RC_1RD0RE_1LE0RE_1LG0LF_1LD0RA_1RF---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D C (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1132_06 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA1RD_---0RF_1LA0RF_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA1LD_---0LF_1RA0LF_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1132_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RD_0RE1RG_1LF---_1LA0RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LD_0LE1LG_1RF---_1RA0LA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1132_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RD_1LA1LE_1RE1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LD_1RA1RE_1LE1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1132_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0LF_0LA0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1132_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_0RD1RF_1LB0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_0LD1LF_1RB0LG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1132_11 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RD_1RB0RF_1RG0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LD_1LB0LF_1LG0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1132_12 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA1RG_---0RF_1RC0RG_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA1LG_---0LF_1LC0LG_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1132_13 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RE1LD_0LC1RB_1RF0RG_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0LE1RD_0RC1LB_1LF0LG_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1132_14 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LD0RC_0RA0LE_---1LF_1LG0LF_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1132_15 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1RC_1LE1RE_1LA0RF_0RE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD1LC_1RE1LE_1RA0LF_0LE1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1132_16 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RE1LD_1LC0LF_1RA0RB_---0LG_1LB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1132_17 : ~halts (TM_from_str "1RB0LB_0RC---_1RD0RE_0LE0RD_0LA1LF_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1132_18 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LD1LA_1RE---_1RF0LE_0RF0RG_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1132_19 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE1RD_1RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE1LD_1LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1132_20 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE1LD_1RE1LG_1LA1LE_1LA0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1132_21 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LA_1RE1LA_1RF1LE_1RG0RF_0LC1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1132_22 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0RF_1LA0LA_1LB1RF_0RG1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0LF_1RA0RA_1RB1LF_0LG1LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1132_23 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD1RG_1LE0RD_0LE1LF_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD1LG_1RE0LD_0RE1RF_1LB0LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1132_24 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RB1RA_1LA1RE_0LF1RG_---1LD_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
