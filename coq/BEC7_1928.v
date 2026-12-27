(* BEC7_1928.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1928) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1928_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1RB---_1RA0LG_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1928_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RB0LE_1LC0LF_0LG1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1928_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1RA1LF_1LG0LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1928_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_0LE0LF_0LF1LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1928_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1RA0LF_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1928_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE1LG_0LF0LE_1RA0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1928_06 : ~halts (TM_from_str "1RB1LA_0LC0RE_1RE1RD_1RC---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LE_1LE1LD_1LC---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1928_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE---_0LF1LA_0LG1RD_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1928_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE1LF_0LF1RA_0LG---_1RD1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1928_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1RC1LE_0LF1RA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1928_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE1LG_0LG1LF_0LG---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1928_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1RE1LC_1RC1RF_1LG---_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1928_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LA_0LF0RC_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1928_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LF_0LF0RC_1LG0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1928_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LG_0LG0LF_1LG---_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1928_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1RC1LE_0LF0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1928_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LE1LF_0LF0LD_1RA0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1928_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LE1LG_0RE1LF_0LG---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1928_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RG_1LE1LA_0LF1LD_1RA0LC_0LD---") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1928_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD0LF_0LE1RC_1LC0LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1928_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1LG1LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1928_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1RG1RF_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1928_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RC_0LG0LF_0RE1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1928_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RG_1RG0LF_1RC1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1928_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RC_0RE---_1RA0LF_1LG1LE_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
