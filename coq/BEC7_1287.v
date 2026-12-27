(* BEC7_1287.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1287) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1287_00 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RD1LC_1RF1LE_1LD0LE_---0RG_1RA0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1287_01 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LC0LD_1RB0LA_1RG1LF_1LE---_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1287_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0LG_0LF0LF_1LA0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LF_0LF0LF_1RC0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1287_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0RE_0LF1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1287_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE1LE_0LF1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RE_1LE0LF_0LD1LA_0RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1RE0LG_0RE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LG1RC_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LD0LE_1RF1LG_1RG0LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LG_---0LF_1RF0LG_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE0LG_0RF1LF_1RC---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG0RC_0LA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0RE1LF_0LA---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LG_0LF1LE_1LA---_1RE0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_0LE1LE_1LE1LF_0LA---_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LG_0RE---_0RF0LA_1LF0LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_17 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LD1LB_0LE1LA_0RF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_18 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA1LD_0LE1RB_1RF---_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_19 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RD1RC_0LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1LD1LC_0RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_20 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE1RG_1LA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_1287_21 : ~halts (TM_from_str "1RB1LA_1LC1RC_---1RD_0RA0LE_0LG1LF_1RA1LD_1LF0RD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D B (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;0;1] [1;1;0;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_22 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RE1RD_---1RC_0RF0RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1LE1LD_---1LC_0LF0LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1287_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1LE_0RE1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1287_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_1LF1LE_0LD0LC_1LA1LC_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.
