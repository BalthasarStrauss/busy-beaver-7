(* BEC7_1391.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1391) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1391_00 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0LB_1RF1RD_1RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0RB_1LF1LD_1LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1391_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RE1LD_1RG1RF_1RE0RC_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LE1RD_1LG1LF_1LE0LC_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1391_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RE1LD_1RG1RF_1RE0RC_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LE1RD_1LG1LF_1LE0LC_0RC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1391_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RD1LA_0RB1RE_1LF0RG_1RB1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LD1RA_0LB1LE_1RF0LG_1LB1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1391_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LF1LA_---1RE_0RC0RE_1RF1RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RF1RA_---1LE_0LC0LE_1LF1LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1391_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LF1LA_---1RE_0RC0RF_1RG0RE_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RF1RA_---1LE_0LC0LF_1LG0LE_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1391_06 : ~halts (TM_from_str "1RB0LA_1LC1RA_0RD0LC_1RE0RF_1RF1RC_1LA1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LA_0LD0RC_1LE0LF_1LF1LC_1RA1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1391_07 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD---_1LB0RE_0RF1RF_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD---_1RB0LE_0LF1LF_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1391_08 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_0RB1LC_1RA1LF_---1LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1391_09 : ~halts (TM_from_str "1RB0LB_1LC1LD_0LE1LA_---1LC_1RF0LE_0RF0RG_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1391_10 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD0LC_1LB0RE_0RF0RG_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD0RC_1RB0LE_0LF0LG_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1391_11 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RC_0LE1LD_1RF1LG_1RC0RG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_1391_12 : ~halts (TM_from_str "1RB0LC_0LA1LC_0RD0RC_0LE0RG_1LF---_0LG1LB_1RC1LD") c0.
Proof. solve_becpos7_vm 1000%N 4%nat E G (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1391_13 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1RF_1LE1RB_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD1LF_1RE1LB_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1391_14 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RD0LG_1RE1LD_1RF0RE_0LB1LA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1391_15 : ~halts (TM_from_str "1RB0LC_1LC---_1LG0LD_0RD0RE_1LF1RE_1LC1LA_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1391_16 : ~halts (TM_from_str "1RB0LC_1LC---_1LG0LD_1RE1LC_1RF1LE_0LG0RF_1RE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1391_17 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1LA0RG_1LE1RF_---0RA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1RA0LG_1RE1LF_---0LA_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1391_18 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LF1LD_1RE0LG_0RE0RC_1LA---_0LD1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1391_19 : ~halts (TM_from_str "1RB0LC_1RC0LF_1RD1RA_1RE1RG_1LB0RD_0LB1LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RF_1LD1LA_1LE1LG_1RB0LD_0RB1RE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1391_20 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RF_1RB1LE_1LB1LD_0LD0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1391_21 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1LD_1RE1LC_0LD0RC_0RG0RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RA1RD_1LE1RC_0RD0LC_0LG0LB_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B C (@nil Sym) (@nil Sym) [0;1] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1391_22 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RC1LB_1LE---_0LF0LD_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1391_23 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_1RE1LA_0RE0RF_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_1LE1RA_0LE0LF_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1391_24 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_0RA1LE_0RG1LF_1RG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.
