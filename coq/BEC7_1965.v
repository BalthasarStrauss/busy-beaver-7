(* BEC7_1965.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1965) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1965_00 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD1RC_1LE0RC_1RB0LF_0LA1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1LD1LC_1RE0LC_1LB0RF_0RA1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1965_01 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD0RD_0RE1RB_1LF1RD_0LA0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD0LD_0LE1LB_1RF1LD_0RA0RG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1965_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RA_0LE1LD_0RB1LB_1LA1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1965_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RA1LE_1RF1LE_---0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1965_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_0LG1RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1965_05 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RG_1LE0RC_1LA---_0LE0LB_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1965_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RG_1LE1RD_0LA0LE_1LA0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD0LG_1RE1LD_0RA0RE_1RA0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1965_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LC1LD_1RE1RD_1LA0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RC1RD_1LE1LD_1RA0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1965_08 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1RC_1LE0RC_1RB0LF_0LA1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD1LC_1RE0LC_1LB0RF_0RA1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1965_09 : ~halts (TM_from_str "1RB0LG_0LB1LC_1LA0RD_1RC1RE_1RC1RF_0RC---_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1RC_1RA0LD_1LC1LE_1LC1LF_0LC---_0RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1965_10 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LE1LA_1RF---_1LB0RF_0LD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1965_11 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LE1LA_1RF---_1LB0RF_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1965_12 : ~halts (TM_from_str "1RB0LG_0LC1LG_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1965_13 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA0LB_1RB1LF_0LC1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1965_14 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA0LD_1RB1LF_0LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1965_15 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LC_0LB0RD_0LF1RC_0LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1965_16 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1RA_0LE0RD_1LC1LF_0LB1LA_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1965_17 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD---_1LE0RA_1LF0RE_0LF1LA_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD---_1RE0LA_1RF0LE_0RF1RA_0LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1965_18 : ~halts (TM_from_str "1RB0LG_0RC1RD_0LD---_1LE1RA_1RF1RE_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_0RD---_1RE1LA_1LF1LE_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1965_19 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RD1LA_1RE1LD_0LF0RE_0RC1LF_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1965_20 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD0LE_1RF1LE_1RB0RF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1965_21 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE1RD_---0RC_1LF1RE_1LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1LE1LD_---0LC_1RF1LE_1RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1965_22 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LC_0RE1RA_0RB1RF_---0LD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1965_23 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1RA---_0RB1RE_1LF0LA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1965_24 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD1LA_1RE0LD_0RE1RF_1LC1RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
