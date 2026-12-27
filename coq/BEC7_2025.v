(* BEC7_2025.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2025) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2025_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LE_1LC1LG_1RF1LE_0RC0LA_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2025_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_1LE1LF_1RD0RB_1RC0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2025_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG1LF_0LA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2025_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_1LE0LE_0LF1LE_1LA---_1LD1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2025_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LD_0LE0RB_1LG1LF_1LD---_1LA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2025_05 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_1LC1LE_0LF---_1RG0LE_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2025_06 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_1LD1LE_0LF---_1RG0LF_0RG1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2025_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LC1LD_0LA0LE_1RF1LG_0RB0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2025_08 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD1LE_1LC1LD_0RE0LA_---1LG_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2025_09 : ~halts (TM_from_str "1RB1LA_1LB0RC_1LB1LD_0LE---_1RF0LD_0RF0RG_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2025_10 : ~halts (TM_from_str "1RB1LA_1LC0LB_1RD1LB_1RE0RD_1RF1RG_1RA0RC_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2025_11 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA0LD_1LE1LG_1RF1LE_0RB0RF_1LE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2025_12 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA1LD_0LE1LG_1RF1LE_0RB0RF_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2025_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1RD_1LE0RD_0LE0LC_1RG0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1LD_1RE0LD_0RE0RC_1LG0LB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2025_14 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0RD_1RA0LE_1LF1LD_0LG0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2025_15 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD1RC_0RE0RG_1LF0RE_0LF0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LD1LC_0LE0LG_1RF0LE_0RF0RA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2025_16 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LC1LA_0LE1RD_1RE1RF_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RC1RA_0RE1LD_1LE1LF_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_2025_17 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1LE1LG_1RF0LE_0RF0RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2025_18 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0RB_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2025_19 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0RE1LG_0RE0RB_1RE0LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2025_20 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE0RA_1LA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2025_21 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE1RB_0RB---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2025_22 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_1LE0RA_1LF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2025_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RE_0LF1LA_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2025_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0RE_1LA0RD_0LG---_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
