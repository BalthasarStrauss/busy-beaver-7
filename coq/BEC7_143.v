(* BEC7_143.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 143) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_143_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LG1LD_0RB1RA_1LA1LF_1LA1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_143_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RC_1RC1LD_0LF1LG_---0LG_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat D C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_143_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RA1LB_1LA1LE_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_143_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1RE1LC_1LF1LA_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_143_04 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0LC_1RE1RG_0LA0RF_0RB---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0RC_1LE1LG_0RA0LF_0LB---_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_143_05 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD1RC_0RB0LD_1RC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD1LC_0LB0RD_1LC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_143_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RC_0LA1LD_---0LG_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA0LC_0RA1RD_---0RG_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_143_07 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RG_1LE1RC_0LA0RF_1LD1LG_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LG_1RE1LC_0RA0LF_1RD1RG_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_143_08 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD0RG_1LA0RF_0LA1RD_1LE1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RE_0LD0LG_1RA0LF_0RA1LD_1RE1LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_143_09 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RC_0LA1LD_0RD1LB_1LA1LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_143_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RE_1RA1LD_0RC0RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LE_1LA1RD_0LC0LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_143_11 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF0LG_1LA0LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_143_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE0LA_0LF0RD_1LA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_143_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE0RG_1RF1LA_1LF0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_143_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RC_0LD0LA_1RF1LA_1RG---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LC_0RD0RA_1LF1RA_1LG---_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_143_15 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LG1RA_0LA1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RG1LA_0RA1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_143_16 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RG_1RF0LE_0LA1LC_---1RB_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LG_1LF0RE_0RA1RC_---1LB_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_143_17 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RE_1LA0RC_0LF1LD_1RC0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LE_1RA0LC_0RF1RD_1LC0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_143_18 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD0RA_0LE---_1RF1RE_1LB0RE_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD0LA_0RE---_1LF1LE_1RB0LE_0RB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_143_19 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1LE---_0LA1LD_0LG1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_143_20 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_1LE---_0LA1LD_1LC1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_143_21 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD---_1LE1RC_1LF0LE_0RA1RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD---_1RE1LC_1RF0RE_0LA1LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_143_22 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RG_1LE---_1LF0LE_1RG1LA_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LG_1RE---_1RF0RE_1LG1RA_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_143_23 : ~halts (TM_from_str "1RB0LF_1LC0LB_1LD1LB_0RE---_1LF1RE_1RA1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_1RD1RB_0LE---_1RF1LE_1LA1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_143_24 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1RE_1RF---_1LD1RG_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
