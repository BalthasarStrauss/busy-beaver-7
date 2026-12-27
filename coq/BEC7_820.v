(* BEC7_820.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 820) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_820_00 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE0LD_1LE---_1LF0LG_1LA0LD_0LE0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_820_01 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0RB_1RC---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_820_02 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0RE1LG_0RE0RB_1RE0LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_820_03 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LG1LD_0LE0LF_0RE0RB_1RE0LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_820_04 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_0LE1RA_0LF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_820_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RA_1LG0LF_1LE---_1RB1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_820_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1LA1LF_1RF0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_820_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_0RE1LA_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_820_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0LE1LD_1RF0LG_0RA1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_820_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1LC_0LF0RA_1LD0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_820_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_0RB1LE_0LF0LC_1LA1RC_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_820_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RD_1RC1LE_0LF1LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_820_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RE_0LG1LC_0LF1RF_1LA---_1RF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_820_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1RD0LG_0LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_820_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LB_0LE1LG_1LF1LD_1LA0LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_820_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LE_1LF0LE_1LG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_820_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF0RD_0RC1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=1 *)
Lemma bec7_820_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LA1LE_0LF0RA_1LC0LG_0LC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_820_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0LC0RF_0LG0RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_820_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_1LC0LF_0RE---_0LC0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_820_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1LA0LE_1LF0RC_1LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_820_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1LA0LE_1LF1RF_1LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_820_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1LG0LA_1LF0LA_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_820_23 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1RG_1RE1RD_1LF0RE_0LF0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA1LG_1LE1LD_1RF0LE_0RF0RA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_820_24 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1RG_1RE1RD_1LF0RE_0LF0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA1LG_1LE1LD_1RF0LE_0RF0RA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
