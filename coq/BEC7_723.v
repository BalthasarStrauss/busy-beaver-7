(* BEC7_723.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 723) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_723_00 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LE1LD_0LC0RE_1RA1LF_0LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_723_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_1LE0LG_1LF1LD_0RB1RG_1RB0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_723_02 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LG1LD_1LE1LE_1LF1LD_0RB0LF_1LA---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_723_03 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_---0LF_1RG0LG_0LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_723_04 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1LF0LE_0RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_723_05 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RE1LF_---1RA_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_723_06 : ~halts (TM_from_str "1RB0RA_0LC1RE_1RB1LD_1LC0LF_0RG0RA_1RB0LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_723_07 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LD1LB_1RE1LF_1RA1LE_1RA0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_723_08 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE0LF_1LG1LF_0LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_723_09 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1LF_1LE1LG_0LA0LF_1LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_723_10 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE0LC_1RF1LC_1RA1LF_0RF0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_723_11 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LB_1LE0LC_1RF1LC_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_723_12 : ~halts (TM_from_str "1RB0RA_0RC1LG_0LD0RC_1LE---_0LF0LC_1RA1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_723_13 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LG_1RF1LC_1RA1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_723_14 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LD_1LE0LG_1RF1LC_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_723_15 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD0LG_1LE1LF_---0LF_1RC0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_723_16 : ~halts (TM_from_str "1RB0RA_1LB1LC_0LD0RG_1LE0LC_1LF1LC_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_723_17 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RG_1RF---_1LF1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_723_18 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF1LD_0LE0RF_1LC1LG_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_723_19 : ~halts (TM_from_str "1RB0RA_1LC0LE_---1LD_0LE0LG_1LF1RA_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_723_20 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RD0LC_1RE1RF_1LG1RF_1RA0RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_0LD0RC_1LE1LF_1RG1LF_1LA0LB_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_723_21 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LD1LC_1LE1LG_1LF---_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_723_22 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RD0LD_1LB0LE_1LF0LF_1RA1LE_---1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_723_23 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0RE---_0LB1LE_1RA1LF_0LD0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_723_24 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0RD_0LB1LE_1LD---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
