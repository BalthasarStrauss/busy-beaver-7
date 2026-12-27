(* BEC7_509.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 509) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_509_00 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD1RC_0RE0RC_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD1LC_0LE0LC_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_509_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RD_1LA0LF_1LG---_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_509_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_509_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_1RA1LF_1LA1LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_509_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1RD_0LE1RA_0LF1LD_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_509_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LF1LC_0LD0RA_1RA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_509_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_509_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1RA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_509_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RB1RF_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_509_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LD_0LE0RA_1LF---_1RG1LG_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_509_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0LC_1LF0LG_1RA1LD_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_509_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_---1LE_1LF0RC_1RG0LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_509_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LF1LE_---0LF_0RC1LF_1LA1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_509_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LF1RD_1LD0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_509_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_0LA0LF_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_509_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LG1LE_0LF0RD_1LD0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_509_16 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_1RE0LG_1LF0RE_0LF0LA_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_1LE0RG_1RF0LE_0RF0RA_0LC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_509_17 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1LF1LG_0RE---_1LD1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_509_18 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RD_---1RE_0RF1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LD_---1LE_0LF1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_509_19 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LD---_0RE1RD_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0RD---_0LE1LD_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_509_20 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RG_1RE0RF_1LA0RA_0LB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD1LG_1LE0LF_1RA0LA_0RB0RB_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B F [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_509_21 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0RG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LG---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_509_22 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LG_1LE---_1LA1LA_1RB0RF_1LC0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat C F F (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_509_23 : ~halts (TM_from_str "1RB1LC_0LC1LE_0LA1RD_1LB---_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_509_24 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LC_1LG1RE_1RF0RE_0LB1RE_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.
