(* BEC7_913.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 913) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_913_00 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_1RC0LE_1LF0RG_1RA1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_913_01 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_0RG1LC_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_913_02 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RD1LB_1LE1RA_1LG0LF_1LC1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_913_03 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE0LC_1LG1LF_0LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_913_04 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0RE_1LE0LG_1LF1LC_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_913_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1RF---_1RA1LF_1RG0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_913_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0LF_1RA1LE_0RG---_0RG1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_913_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD1LB_0RG0LE_1RA1LE_1LC0RD_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_913_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_0RB1LF_0RB1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_913_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_1LC0LG_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_913_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RC1LD_0LE1RE_0RB1LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_913_11 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1RB0LG_1LE0LF_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_913_12 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_0LG0LF_---1RE_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_913_13 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LE0LD_1LE---_1LF1LC_1RA1LF_0LD0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_913_14 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1LD_0LE---_1LB0LE_1RA1LF_0RA0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_913_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1LD_1LE0LF_0LF---_1LG0LF_1LC1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_913_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RF0LD_1LE0LC_1RA1LC_0RA0RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LF0RD_1RE0RC_1LA1RC_0LA0LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_913_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RF0LD_1LE0LD_1RA1LC_0RA0RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LF0RD_1RE0RD_1LA1RC_0LA0LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_913_18 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_0LG0LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_913_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LE_1LC0LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_913_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF1LD_1RC0LE_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_913_21 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LE1LD_0LE0LG_1LF0RB_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_913_22 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LG1LD_1RE0LA_---1LF_1LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_913_23 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA1LC_0RF0RB_1RB1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_913_24 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD1LC_0LE0LE_0LF1LE_1RG1RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
