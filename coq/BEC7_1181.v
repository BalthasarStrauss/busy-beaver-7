(* BEC7_1181.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1181) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1181_00 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA0LD_0LE0RD_1RF---_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1181_01 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC0RD_0LE1LA_1LD0LF_1LG---_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1181_02 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD0LD_1LE1RB_1LF0LG_1RA0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1181_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LD1RC_0LE0LD_1RE1RF_0LA---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RD1LC_0RE0RD_1LE1LF_0RA---_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1181_04 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_0LE0LG_1RF0LE_0RF0RB_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1181_05 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA0LD_0LE0RF_1LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1181_06 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0LF_1RC---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1181_07 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE1RD_---1RC_1RG0LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1181_08 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_0RD1LE_0RF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1181_09 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_1LE1RB_1LF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1181_10 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LE0LD_0RD0RB_1LF0LA_1RB---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1181_11 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RD1RC_1RE---_1LF0RE_0LF0LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LD1LC_1LE---_1RF0LE_0RF0RG_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1181_12 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD0LA_0RE0RD_1RF0LB_0RG0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD0RA_0LE0LD_1LF0RB_0LG0LE_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1;0] [0;0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1181_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_1LA1LF_1RF0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1181_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RE_0LG1RF_0LA---_1RB1LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1181_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0RE_0RE1LA_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1181_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1RF0LG_0LC1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1181_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LE0RC_0LF1RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1181_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RB1LF_1RF1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1181_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG0RE_0LF---_1LC1LD_1RF1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1181_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LA1LE_0LF0RE_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1181_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LF1LC_0RA1RA_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1181_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LE1LE_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1181_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0RF_1LF0LE_1LG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1181_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_1LE0LF_0RD0LD_1LG---_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
