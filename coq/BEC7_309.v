(* BEC7_309.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 309) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_309_00 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_1LE---_0RF1RF_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_309_01 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LB_0RE1LF_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_309_02 : ~halts (TM_from_str "1RB0RA_0LC0RE_---0LD_1LE1RE_1RF0RC_0LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_309_03 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RF0LD_1RE1LF_1RA---_1RA0LG_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_309_04 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LD1LC_1RE---_1LF1LE_1RG0LF_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_309_05 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA1LD_0LE0LG_0LF---_0RB1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_309_06 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_1LE0LG_1LF1LD_0RB1RG_1LD0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=10 *)
Lemma bec7_309_07 : ~halts (TM_from_str "1RB0RA_0LC1RA_0RB1LD_1LE0LF_1RC0LD_1LC1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A B [0] [1] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_309_08 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB1RF_1RB0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_309_09 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD1LE_1RE---_1LF0LC_1LG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_309_10 : ~halts (TM_from_str "1RB0RA_0RC0RB_1LD1RB_0LE---_1LF0LD_1LG1LD_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LB_1RD1LB_0RE---_1RF0RD_1RG1RD_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_309_11 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD1LE_1LB---_0LF1LC_1RG0LG_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_309_12 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RF---_0RG1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_309_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LE_0LB1RG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_309_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0RG0RE_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_309_15 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_1RC0LF_1RA0RB_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_309_16 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE0RB_1RC1LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_309_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LB---_0LD1LF_1RA1LF_0RE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_309_18 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LB---_0RE1LF_1RA1LF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_309_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_0RB1LE_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_309_20 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_0RB1LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_309_21 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RC_1LB0RF_0RG1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LC_1RB0LF_0LG1LA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_309_22 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_1RC---_1LG0LF_1LE1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_309_23 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0LG_1LC0LD_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_309_24 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RG1LD_0LE---_1LF0LE_1LC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
