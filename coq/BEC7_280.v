(* BEC7_280.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 280) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_0LG1LB_1LF0LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_0LF0RB_1LA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LF1LE_1RC---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LA1LE_0LD0LF_0RE1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_280_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_1LG0RE_0LC1RF_1LC0RE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_05 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1RE_0RC1RD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD1LE_0LC1LD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_280_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD0RG_1RA0LA_1LF0LE_1RC0LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_07 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD---_1LE0RD_0LE0LA_0RG1RF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD---_1RE0LD_0RE0RA_0LG1LF_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_08 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD1RG_0RE---_1LF0RE_0LF1LA_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD1LG_0LE---_1RF0LE_0RF1RA_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_09 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RC_1LE1RD_0LF0LE_1RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD1LC_1RE1LD_0RF0RE_1LB1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_280_10 : ~halts (TM_from_str "1RB1LB_1LB0RC_---1LD_1RE0LG_0RE1RF_1LC1RA_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_280_11 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD1RC_0RB0LD_1RC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD1LC_0LB0RD_1LC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_280_12 : ~halts (TM_from_str "1RB1LC_0LA0LB_0RD0RE_1RF1RE_1RC0LG_1LB1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0LD0LE_1LF1LE_1LC0RG_1RB1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_280_13 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0LC_1LE0LG_1RF1LE_0RB0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_280_14 : ~halts (TM_from_str "1RB1LC_0LC---_1RD0LC_1LA0RE_0RG1RF_1RG0RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1LD0RC_1RA0LE_0LG1LF_1LG0LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=01 d1=01 *)
Lemma bec7_280_15 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LE0LF_1LG1RA_---1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D B [0;1] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_280_16 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LC_1LF1RE_1RD0RE_0LG0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C E D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_280_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LD---_1RE0LB_1RF1LE_1RG0RF_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_18 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD1LG_1RE1LD_0RE1RB_1RE0LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_280_19 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_1LE0LF_1RF0LE_0RF0RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F A [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_20 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_1LE1LD_1RF0LE_0RF0RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_280_21 : ~halts (TM_from_str "1RB1LC_1LC0LG_0RD0LC_1LB1RE_---0RF_1RA0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RG_0LD0RC_1RB1LE_---0LF_1LA0LG_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_280_22 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1RA0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_280_23 : ~halts (TM_from_str "1RB1LC_1RC1LE_0LD0RF_0LE1LA_1LB1RG_1RB0RC_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_280_24 : ~halts (TM_from_str "1RB1LD_0LC1RB_0RE1RD_1LA0RC_1RF---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_0LE1LD_1RA0LC_1LF---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
