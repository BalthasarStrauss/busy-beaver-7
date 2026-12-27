(* BEC7_897.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 897) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RF_1LF0LF_1RC0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LB0LE_0LF1LE_1LG---_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LC1LE_1LG0LF_0LA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG0RC_0LA1LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG0RC_0LA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0LA0LF_0RD---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0LF0RB_1LA---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_1RC0LF_1RE---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_897_08 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD0LC_1RE1LC_1RF0RE_0LA0RB_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_09 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD---_1LA0LA_1RF0LE_0RF0RG_1LC1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_10 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD---_1LE0RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD---_1RE0LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_897_11 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RE0LD_0LC---_1LB1LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_12 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RE0RD_0LC1RD_1RF---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_0LE0LD_0RC1LD_1LF---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_13 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA0LD_1LE---_1RA1RF_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_14 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA1LD_0LE---_0RF1RA_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_897_15 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC0RD_1RF1LE_1RC1LG_1LE0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC0LD_1LF1RE_1LC1RG_1RE0LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_897_16 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RC0LD_1RE0RA_0RF---_1RA0LG_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_17 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RG1RD_0RE1RD_1LF1RE_0LA0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LG1LD_0LE1LD_1RF1LE_0RA0RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_18 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE0RB_1LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_19 : ~halts (TM_from_str "1RB1LA_1LC1LF_0RD1LD_1LE0LA_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_20 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_1LE---_0LF1RG_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_897_21 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LA0RD_0RC1LA_1RC0LF_1LE1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_22 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD1RC_0RB1LE_1LF0RE_0LF0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LD1LC_0LB1RE_1RF0LE_0RF0RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_897_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1LA0LF_1RG---_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_897_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1RG0LF_1LE---_0LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
