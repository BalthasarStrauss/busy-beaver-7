(* BEC7_1906.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1906) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LF_1RC0LD_1LG1RC_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LG_---0LF_1RF1LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RC_0LF0LF_1LG1LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RE0LE_0RF1LE_1LF1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RE0LG_0RC1LF_1LE---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1RF1RF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0RG1LF_0LA---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LG_---1LF_0LA1LE_1RF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1906_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RA_0LE1LD_1LG1LF_0LD---_1LA1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1906_09 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1RF_1LE0LD_---0LA_1RC0RF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD1LF_1RE0RD_---0RA_1LC0LF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_10 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RE0RD_0LC1RD_0RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_0LE0LD_0RC1LD_0LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_11 : ~halts (TM_from_str "1RB1LA_1LC0LD_0LF1RD_1RE1LD_0RB0RE_0LG1LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_12 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0LD_1RE0LA_1RD1LG_1LG1RC_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_13 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1LD_1RE0LD_0RE0RB_1LG0LA_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1906_14 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_0LE0LG_1RF0LE_0RF0RB_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1906_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0RA_1RA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1906_16 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LD0LC_0RE0RA_0RG1RF_0RE---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LB_1RD0RC_0LE0LA_0LG1LF_0LE---_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1906_17 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RD1RC_1LE0RC_0LE1LF_0LB1RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LD1LC_1RE0LC_0RE1RF_0RB1LA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_18 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RD1RD_1RE1RC_1LF1RE_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LD1LD_1LE1LC_1RF1LE_0RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1906_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_1LF---_1LA0RG_1LE0LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1906_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_1RB1RA_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1906_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_1LB0LE_1RA0LF_---1LG_1LE0RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1906_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RE0LD_1LF0LE_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1906_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_0LB1LE_0LF0LB_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1906_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LF1LE_0LD1RC_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.
