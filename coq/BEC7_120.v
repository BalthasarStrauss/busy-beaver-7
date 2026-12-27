(* BEC7_120.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 120) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_120_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF0LD_1LE0LF_0LB---_1RA0RG_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_120_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_1RE1LF_1RF0LG_1LC1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_120_02 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LD1LC_1RE1LD_1RD1RF_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_120_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE0LD_1LF0LG_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_120_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LG_1LC0LD_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_120_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_0LE---_0LF0LE_1RC0LA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_120_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RB1LD_1LE0LF_0LF---_1LG0LF_1LC1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_120_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LB0LE_1LF0LF_1LG1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_120_08 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LF1LD_0LE1LC_1LC---_1RG0LG_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_120_09 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB0LC_1RB0RF_0LC0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB0RC_1LB0LF_0RC0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_120_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LB---_1RA1LD_0LG1LA_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_120_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_0LB0LG_1RA1LE_1LG1RB_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_120_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1LC_1LE1LG_1LF---_1RA1LF_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_120_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_0LE---_1LB0LE_1RA1LF_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_120_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD1LB_1RC1LE_1LD0LF_1LE0LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_120_15 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD1LB_1RG1LE_1LD0LF_1LE0LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_120_16 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1LD_1RC0LE_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_120_17 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0LE_0RB1LC_0LD1LF_1RG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_120_18 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RF_1LE1LD_1RF0LG_---1RA_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A B [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_120_19 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD0RC_0RE1LE_0LA1RF_0LD1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_120_20 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1RF_1LE1RD_0RF0LE_1LD1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD1LF_1RE1LD_0LF0RE_1RD1RB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_120_21 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD---_0LE1LD_1LF0LE_1LG1LE_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_120_22 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_0RF1LE_1LD0LE_0LE1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LD_0LF1RE_1RD0RE_0RE1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_120_23 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1LG_---1LE_1LG0LF_1LG0LC_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_120_24 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RC_0LE0LD_1RF1LE_0RG1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LC_0RE0RD_1LF1RE_0LG1LA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
