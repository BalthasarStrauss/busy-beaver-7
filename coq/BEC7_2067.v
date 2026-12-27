(* BEC7_2067.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2067) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2067_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE---_1LG1LF_0LD1LA_1RF1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_1LF1LE_0LG---_1RG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0RC1LF_1RD---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RC1LE_1LG0LF_0LA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2067_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RA_0LE0LF_1LA1LC_1LG1LD_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2067_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RF_1LE1LG_0LA0LD_1RC0LD_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_06 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LD1RC_1LG0LA_1RF1LE_0RB0RF_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2067_07 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC1LD_0RD1RE_0RF0LA_1LA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC1RD_0LD1LE_0LF0RA_1RA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_2067_08 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD1LA_0LE1RC_0LF---_0LG1LE_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2067_09 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RD0LB_1LE0RE_1RA0LF_0LG---_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_10 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE1RD_0LA1RC_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE1LD_0RA1LC_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_11 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RF1RD_---1LE_1RC1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0LF1LD_---1RE_1LC1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_12 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE1RD_---1RC_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE1LD_---1LC_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_13 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0RB_1RA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_14 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LD1LD_1RE0LE_---1LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE0LD_0RD0RB_1RA0LG_1RD0LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_16 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LE0LD_0RD0RB_1LF0LA_0RA---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2067_17 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0RD_0RC1LA_1RC0LF_1LE1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_2067_18 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD0LA_0RE0RD_1RF0LB_1RG0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD0RA_0LE0LD_1LF0RB_1LG0LE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1;0] [0;0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_19 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD---_0RE1RD_1LF1RE_0LA0LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD---_0LE1LD_1RF1LE_0RA0RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2067_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF---_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2067_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LG1LE_0RF---_1LG1RB_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_2067_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0LF1LE_0RE1LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2067_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1LC_0LF0RA_0RB1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2067_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_0RB1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
