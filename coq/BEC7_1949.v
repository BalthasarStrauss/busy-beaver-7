(* BEC7_1949.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1949) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_00 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LE1RD_0RA0LE_1LF1RE_0RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_0RE1LD_0LA0RE_1RF1LE_0LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1949_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF0RB_1LE0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF0LB_1RE0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1949_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0RE1LB_---1RF_0RG1RD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_0LE1RB_---1LF_0LG1LD_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1949_03 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1LE_1RF0RE_0RA0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1RE_1LF0LE_0LA0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1RE_1RF0RA_0LE1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1LE_1LF0LA_0RE1RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_05 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LD_0RF1RF_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RD_0LF1LF_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1949_06 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_1RE0RB_---1RF_1LA1RD_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_1LE0LB_---1LF_1RA1LD_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0LF0RA_1LA0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0RF0LA_1RA0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1LA0LF_0RA1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1RA0RF_0LA1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_09 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD1RC_1LE0LD_0RE1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD1LC_1RE0RD_0LE1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1949_10 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0RA_1RE0RE_1LF1RD_1LB0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0LA_1LE0LE_1RF1LD_1RB0RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1949_11 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RA_1LE0RD_0LE1LB_---1LE_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LA_1RE0LD_0RE1RB_---1RE_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1949_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE---_1LF1LA_1LD0LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1LA1LC_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1949_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1RA0LF_1LE1LG_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_1LF0LE_1RA1RC_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE0LD_1LE0RD_0LF---_1RA0LG_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1949_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA0LF_0LD0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RD0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0RE_0LF1LE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1949_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RC_1LF0LG_1RA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LF0LG_0RC1RE_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_0RF---_1LC0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1949_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LG_1LF---_1LC1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
