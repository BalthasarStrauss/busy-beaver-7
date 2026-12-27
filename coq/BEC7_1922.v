(* BEC7_1922.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1922) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1922_00 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA1LD_1LE1LB_1LB---_0RB0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1922_01 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0LC_1RE1LC_1RF0RE_1LA1RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1922_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD0LE_1RF1LE_1RB0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1922_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_0RF0RE_1LD0RC_1RB1RF_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_0LF0LE_1RD0LC_1LB1LF_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1922_04 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD1LA_1RE0LD_0RE0RF_0LA0LC_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1922_05 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_0LE---_1RF0LE_0RF1LA_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1922_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_1LE---_1RF0LE_0RF0RA_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1922_07 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LF1RD_---0RE_0RB0RD_0LF0LA_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1RF1LD_---0LE_0LB0LD_0RF0RA_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1922_08 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RA---_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LA---_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1922_09 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_1RD0LF_1LA1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1922_10 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD---_1LE1LD_1RF0LG_0RF1RA_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1922_11 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_1LD1LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1922_12 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0RB_1LF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1922_13 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LB0LD_1RE---_1LE0LF_1RA1LF_1LE0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1922_14 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RG1LD_1LE1LF_0LF---_0LC1LF_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1922_15 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1RD_0LE---_1RA1LF_1LG0RG_0LD1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1922_16 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LE1LD_0LC0LD_1LF---_1RA1LF_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1922_17 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LG1LD_1LE0RC_1LF1LD_0RB0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1922_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1LC0LF_1RB0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_1922_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC---_1LF0RC_1RB1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1922_20 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_0RG0RG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1922_21 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RC0LF_0LD1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1922_22 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0LA_1LE0RE_1LG0LF_0LC0RF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1922_23 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0LA_1LE0RE_1RG0LF_0LC0RF_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1922_24 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_1LF1LC_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
