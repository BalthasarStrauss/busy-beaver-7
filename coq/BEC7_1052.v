(* BEC7_1052.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1052) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1052_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0RE_1LA1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1052_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1RE_0LG1LF_0LE1RA_1RD---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1052_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_0RB1RE_0LF0LC_1LA1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1052_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LB1LE_0LF1LA_1RD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1052_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RD1LE_0LF1LA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1052_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_1LA1LE_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1052_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RE_0LF1LC_0LG0RF_1RG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1052_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_0RF1RF_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1052_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LA1LE_0LF1RB_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1052_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RE_0LG1LC_0LA1RF_0LA---_0RE1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1052_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC0LD_1RE1LD_0LG1RF_0LA1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1052_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0RE1LF_0LC0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1052_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1RA1LE_0LG1LF_0RG---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1052_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF0LE_1LG1RF_1LF0LA_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1052_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LF0LB_1RE---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1052_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RC_0LF1LB_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1052_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1RA1LE_0LF0LF_1LC0LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1052_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LA_1RE1LC_0LF0LE_1RB1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1052_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RA1LE_0LG1LF_0RG---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1052_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RB_1RE0LG_1RF1RC_1LD---_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1052_20 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RG_0LD0LA_1RF1RE_1LD0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LG_0RD0RA_1LF1LE_1RD0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1052_21 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD1RC_1LE0RD_0LE0LA_---1LG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD1LC_1RE0LD_0RE0RA_---1RG_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1052_22 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_1RE1RD_1LF0RE_0LF0LA_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_1LE1LD_1RF0LE_0RF0RA_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1052_23 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0LF_1LE0RE_0RD1LA_1LC1LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1052_24 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LB1RF_---0RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RB1LF_---0LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
