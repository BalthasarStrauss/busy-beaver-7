(* BEC7_751.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 751) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_751_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE1RG_0LF1LD_1RB0LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RE_1LC1LF_0LD1LA_1LG---_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_751_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RG_1LE---_0LF1LD_1RB0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE---_---0LF_1RG1LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE---_1LC0LF_1RB1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LG_1LG0LF_1RC1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_751_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_0LE---_1LF0RC_1LG0LD_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LA1LB_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LA1RC_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LF_0RE1LF_0LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RD_1LE1RC_---1LF_1LB0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RE_1LC0RG_---1RF_1RD1RG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_751_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RF_1LE---_0LF0LB_1RB0LG_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_751_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD---_0LE0LA_0LF1LD_1RB0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_751_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RA_0LE1LD_1LG1LF_0LD---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_751_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RC_1LE0LA_0LB1LF_0LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_751_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RE_0LE0RB_1LG0LF_1LD---_1LA0LD") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_17 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD---_1LE1RF_1RC1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD---_1RE1LF_1LC1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_18 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD1LF_1LE---_0LA0LE_0RG1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD1RF_1RE---_0RA0RE_0LG1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_751_19 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LC1LD_0LA0LE_1RF0LG_0RF1RC_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_20 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LC1LA_1LE0RE_---1RF_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RC1RA_1RE0LE_---1LF_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_751_21 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LE0RD_0RC---_0RA1RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_1RE0LD_0LC---_0LA1LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_751_22 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE1RB_0RB---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_751_23 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC1RD_0LF1LE_---1RA_0LG1LD_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_751_24 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1LD_1RE0LD_0RE0RB_---1LG_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.
