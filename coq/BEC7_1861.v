(* BEC7_1861.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1861) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1861_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LB1LE_1RF0LF_---1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1861_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0RC0LE_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1861_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG0LA_0LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1861_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LF_0LA1LE_---1LG_0LA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RF_1LE---_0LF1LD_1RB0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1LE_1LE1LG_0LG0LF_1LE---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1861_06 : ~halts (TM_from_str "1RB1LA_0RC0RD_1RD---_0RE1RD_1LF0RE_0LF1LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LD_1LD---_0LE1LD_1RF0LE_0RF1RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_07 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD0LC_1LE0RA_1LC1RE_1LE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD0RC_1RE0LA_1RC1LE_1RE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1861_08 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1LF_1LE---_0LE0LA_1RG1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1RF_1RE---_0RE0RA_1LG1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1861_09 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD1RC_1LE1RD_0LA0LE_1RG0RC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LF_0LD1LC_1RE1LD_0RA0RE_1LG0LC_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_10 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC0RD_1RF1RE_0RD1LG_1LE0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC0LD_1LF1LE_0LD1RG_1RE0LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1861_11 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LD0LB_1RE0LG_0LB1RF_0LG0RE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_12 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RE1RD_0LA1RC_1RF---_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LE1LD_0RA1LC_1LF---_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1861_13 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RD0LB_---0RE_1RF0LA_1LF1LG_0LE0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1861_14 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RE1LD_1RC1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1LE1RD_1LC1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE---_0RF0RG_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_16 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE0RG_0RA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1861_17 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RB1RC_0RE0RC_1LF0RE_0LF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_0LB1LC_0LE0LC_1RF0LE_0RF0RG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1861_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF---_1RG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1861_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1LE_0RA1RA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1861_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RA_1LA1LE_1RD0LF_0LE0LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RA1LE_0LF0RA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_0RF1LF_0LG---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1LF1LD_1RG---_1LC1RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1861_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RG1LF_0LE---_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
