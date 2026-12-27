(* BEC7_561.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 561) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_561_00 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LE---_1RF1LG_1LG0RA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_561_01 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LG1LD_0LE0RC_1LF0LC_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_561_02 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RC0LF_1RC1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_561_03 : ~halts (TM_from_str "1RB0RA_0RC1LF_0LD1LG_0LE---_1RF1LA_1LB0LC_1RA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_561_04 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0LB_1LE0LC_1RF1LC_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_561_05 : ~halts (TM_from_str "1RB0RA_1LB1LC_1LD1RC_1RE0LE_1RF1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_561_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RG_1RE1LF_---1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_561_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0RE1LF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_561_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1RF0LE_0RF0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_561_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LG1LD_0LE0RG_0RF0LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_561_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_0LG---_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_561_11 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RG_1LG1LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_561_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_0RB1LD_0LF---_1LG1RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_561_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LG_0LD0RG_1LE1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_561_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_1RC0LE_0RB1LG_1RA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_561_15 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_0RB1LD_1LF1RC_0RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_561_16 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_1LC0LG_1RA1LF_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_561_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RG1LD_0LE---_0LF1RE_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_561_18 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1RG---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1LG---_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_561_19 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD1LC_1LE0LD_1LF1LG_1RA1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_561_20 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LE0LF_1RA1LC_0LE0LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_561_21 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE1LG_1LC0LE_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_561_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE0LD_1RF0LG_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_561_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_1RC0LE_1LC0LG_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_561_24 : ~halts (TM_from_str "1RB0RA_1LC1RB_---1LD_0LE0LF_1RA1LE_1RG1LF_1LG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
