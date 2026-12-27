(* BEC7_622.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 622) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_622_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_0LE---_1RF1LD_1LG0RC_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_622_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE1RG_0LF1LD_1RA0LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1RG_1LD0LE_0LF1LE_1LA---_1LD1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_0LG1RC_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_622_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LE0LG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1RE0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LA_1LG0LF_0RE1LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LF_---0LF_1RC1LG_1RC1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_622_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LE_1RC0LF_0RF0LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LB0LE_0LF1LE_1LA1LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LF1LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_622_11 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD---_1LB0RA_0LB0RF_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD---_1RB0LA_0RB0LF_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_12 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD---_1LE0RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD---_1RE0LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_13 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA1LD_1LA1LG_1RF1LE_0RB0RF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_14 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LD1RC_0RB0LE_---1LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_622_15 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_1LE0LG_1LF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_622_16 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LD0LC_0RE1LE_0RG1RF_0RE---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LB_1RD0RC_0LE1RE_0LG1LF_0LE---_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_622_17 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RD1RC_1LE0RD_0LE0LA_---0RG_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1LD1LC_1RE0LD_0RE0RA_---0LG_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_622_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1LE_1RE0RA_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_622_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1RE_0LA1RE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_622_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1RE_1LF0RB_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_622_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_1RE1RA_0LG1LF_---0LE_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_622_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_0RE1LC_0LF0RA_1LA0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_622_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1LC_1RA0LF_0RA1LE_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_622_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0RC_1LA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
