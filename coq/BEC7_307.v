(* BEC7_307.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 307) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_307_00 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_0LF1LE_1RF0LB_1LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_307_01 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_1RE1LA_0RA0RC_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_1LE1RA_0LA0LC_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_307_02 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_0RG0LE_1LF---_1LB1RF_0RC1LC") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_307_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC0RF_0LG---_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC0LF_0RG---_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_307_04 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD1RC_1LA0RC_0LA1LD_0LC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD1LC_1RA0LC_0RA1RD_0RC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_307_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LC0LD_1RE0LF_1RB0LG_---1LD_1RA1LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_307_06 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LA1RF_1RB0LA_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RA1LF_1LB0RA_1RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_307_07 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA0LE_1LG0LF_1RA0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_307_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RE1RD_1LF1RC_1LD1RA_1RC0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0LE1LD_1RF1LC_1RD1LA_1LC0RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_307_09 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD1LC_0RD1LA_0LF0LG_1RD0LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_307_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RC_0LA0RF_0LG1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA0LC_0RA0LF_0RG1LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_307_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD1RG_1LA1RF_0RB1LD_1RB0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD1LG_1RA1LF_0LB1RD_1LB0RA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_307_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LF_1LA0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_307_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1LA0LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_307_14 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RF_1LA0RC_0LA1RF_1LG0LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD0LF_1RA0LC_0RA1LF_1RG0RB_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_307_15 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_1LB0LE_1LD0LD_0RC0RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_307_16 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_0LE1LB_1RA---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G A [0] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_307_17 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LF_1LE1RD_0LF0LE_0RA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1RF_1RE1LD_0RF0RE_0LA1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_307_18 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE1RF_1RB0LE_1RG1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE1LF_1LB0RE_1LG1RE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_307_19 : ~halts (TM_from_str "1RB0LF_1LC---_0RD0RC_1LE1RD_1LF1LA_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_307_20 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD1LB_1RE0RD_1LA1RD_1LG0LB_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_307_21 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD1LB_1LF0RE_1RC0RD_0LB0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_307_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_1RE1LG_0RB1RA_1LA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_307_23 : ~halts (TM_from_str "1RB0LF_1LC0RG_---0LD_1RE1RB_1RA1RE_1LA1LF_0RB1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_307_24 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD1LC_0LE0RD_1RC1LA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
