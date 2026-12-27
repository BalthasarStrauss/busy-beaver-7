(* BEC7_2026.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2026) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2026_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1RA0LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2026_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF1LG_1RA0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2026_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LA1LE_0LF1RA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2026_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LF1LE_0LF1RB_1LA0LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2026_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RG1LF_0RG---_1RC1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2026_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LC1RD_0LF1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2026_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LG1LC_1LF1RA_1LA---_0RE1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2026_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LD_0LE0RA_1LF---_1RA1LG_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2026_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA0LE_0RF0RA_0LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2026_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_0RG0RF_1LC---_0LF0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2026_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA1LE_0LC1LF_0RD---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2026_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_0LE1LD_1LF0LE_1RA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2026_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RE_1LF1LE_0LD1RC_1LA1LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2026_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RE1LD_1LG1LF_1LE0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2026_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD0RA_0LE---_0LF1LE_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2026_15 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RG_1RA0RE_1LF1RE_0LD0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LG_1LA0LE_1RF1LE_0RD0RF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_2026_16 : ~halts (TM_from_str "1RB1LA_1RC0RD_0RD0RC_1LD0LE_1LG1RF_0LA---_1RC1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2026_17 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD0LA_1RE1RD_0RF---_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD0RA_1LE1LD_0LF---_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2026_18 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LF_1RE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RF_1LE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2026_19 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_0LA0LD_0RF1RE_1LD1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LG_0RA0RD_0LF1LE_1RD1LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2026_20 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC1LA_0RG1RE_1LC0RF_0RE1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC1RA_0LG1LE_1RC0LF_0LE1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2026_21 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0RC_0RB0LE_---1LA_1LF0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2026_22 : ~halts (TM_from_str "1RB1LB_0RC0LC_0LD1LC_1LE---_1RF1LE_0RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2026_23 : ~halts (TM_from_str "1RB1LC_0LA0RA_0LD---_1LE0LD_1LF0LG_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G B [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2026_24 : ~halts (TM_from_str "1RB1LC_0LC0LA_0LD1LB_1RE0LG_1RF1LE_0RA0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
