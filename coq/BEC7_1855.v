(* BEC7_1855.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1855) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1855_00 : ~halts (TM_from_str "1RB0RA_0RC0RB_1RD0RG_1LE1RD_0LF0LE_1RG1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LB_1LD0LG_1RE1LD_0RF0RE_1LG1RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1855_01 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LG_1LF1LC_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1855_02 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RE_1RF---_1RG0RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1855_03 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0LF1LG_1RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1855_04 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RG_1RF1LE_1RB0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1855_05 : ~halts (TM_from_str "1RB0RA_1LC0LF_---1LD_1LE0RG_1RB0LG_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1855_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0LD_1LE0LG_0RB1LE_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1855_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0LB0LG_0RG1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1855_08 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RB1LD_0LE0LG_0RB1LE_1RA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1855_09 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LG0RE_1RF0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1855_10 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RG1LD_0LE---_0RF0LF_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1855_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RB_0RB1LE_1RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1855_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RD_0RB1LE_0RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1855_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA1RD_1LG0LE_0LD1LF_0LC---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1855_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG1LD_1RE---_1LC0LF_0LE1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1855_15 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_0LG0LF_---0LD_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1855_16 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LE0LF_1RA1LC_0LE0RG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1855_17 : ~halts (TM_from_str "1RB0RA_1LC0RG_---1LD_1RC0LE_1LF0LD_1RG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1855_18 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_0LE---_1LF0LE_1LB1LE_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1855_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD1LC_0LE---_1LF0LE_1LG1LF_1RB1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1855_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1RE0LC_1LD---_1LG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1855_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_0LE0LB_0LF0LD_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1855_22 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RF1LD_0LE0LA_1LB0LG_1RA1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1855_23 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RB0LD_1RA1LG_1RF0RC_1RG---_1LD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1855_24 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1RC_1LG0LE_---1LF_0LC0LD_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
