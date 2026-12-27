(* BEC7_1604.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1604) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1604_00 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_1LA0RD_0LF0RA_0LG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1604_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA1LD_0RB1LF_0RB1RA_0LE---_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1604_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_0LB1LF_0RB1RA_0LG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1604_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LG0LD_0LE---_0RF1LA_1LB0RE_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1604_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA1LD_1LE1RG_0RB---_0RB1RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1604_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD1RC_0RE0LD_1LF0RA_0LC1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD1LC_0LE0RD_1RF0LA_0RC1LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1604_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LE1LB_1LA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1604_07 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LD1LB_0LE---_1RF1LE_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1604_08 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD0LC_0RD0RE_1LF1RE_0LA0LB_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1604_09 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LC_---0RF_1RB1RC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RC_---0LF_1LB1LC_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1604_10 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LD_---0RF_1RB1RC_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RD_---0LF_1LB1LC_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1604_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD1LE_1LA1LB_1RF0LE_0RF0RC_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1604_12 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LF1RD_0LE0RG_0RB1LB_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1604_13 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LG1RD_0LE0RG_---1LF_0LC0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1604_14 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0LC0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1604_15 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0RE0LB_0LF1LB_1RA1LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1604_16 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1RD_1LE0LB_1LG0LF_1LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1604_17 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_1LF0LC_1RG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1604_18 : ~halts (TM_from_str "1RB0RA_0LC0RE_---0LD_1LE1RF_1RF0RC_1LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1604_19 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RD0LD_1RA0LE_1RF1LF_1RG0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1604_20 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1RD_0LE---_1RA1LF_1LG1LD_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1604_21 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1RD1LB_0LF1RC_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1604_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LE0LF_0LG1RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1604_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1LB0LF_1LG0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1604_24 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RE1LF_1RB1RA_0LG0LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
