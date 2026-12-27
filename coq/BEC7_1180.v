(* BEC7_1180.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1180) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_1180_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LC0LE_0LF0LA_1RA1LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B C [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1180_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LE1LF_0LF0LD_1RA1LG_---1RE") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1180_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LF_1LE0LF_0LD1LA_0LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RA_1LD0LE_1LA1LF_1RD1LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1180_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0LA_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1180_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RG_1LE---_0LF1LD_1RA0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1RF_1LD0LE_0LA1LE_---0RG_0LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LA_0RF1LE_1LF1LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1RF_1RC1LE_0LG1RG_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LF_---0LF_1RC1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LG_---0LF_1RC1LD_1RC1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LF_0RE1LC_1LD1RE_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LF1LE_1LG---_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG0RF_0LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LG_---1LF_0LA0RD_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1180_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RF_1LE---_0LF1LD_1RB0LG_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1180_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LA_0LE0LA_1LF1LD_0LG0LD_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1180_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LA_0LE0LA_1LF1LD_1LG0LD_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_18 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD0RG_1RE1RD_1LF0RE_0LF0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LD_1RD0LG_1LE1LD_1RF0LE_0RF0RA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_19 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD---_1LE0RD_0LE1LA_0LG1RF_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD---_1RE0LD_0RE1RA_0RG1LF_1LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1180_20 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RE0RD_1RC---_1LF1RE_0RG0LF_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_1LE0LD_1LC---_1RF1LE_0LG0RF_0RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1180_21 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LE0RD_0RC---_0RA1LF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_1RE0LD_0LC---_0LA1RF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_22 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LF1LD_0RB0RD_1RD1LE_0LE0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_23 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG0LD_0LE0RB_1RF1LE_1RD0RF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1180_24 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA0LD_1LE1LF_0RB---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
