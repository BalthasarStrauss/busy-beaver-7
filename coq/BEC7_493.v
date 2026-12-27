(* BEC7_493.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 493) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_493_00 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC1LD_0RE1LA_0RF1RD_1LB1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC1RD_0LE1RA_0LF1LD_1RB1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_493_01 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1RA_1RE0LD_0RE0RB_1LG0LA_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_493_02 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1LE1LG_1RF0LE_0RF0RB_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_493_03 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG1LD_0LE0LF_1RF0LE_0RF0RB_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_493_04 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG1LD_1LE0RA_1RF0LE_0RF0RB_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_493_05 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE1LG_0RE0RB_1RE0LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_493_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RA_1LA1LF_0RG---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_493_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1LC_1LF0RA_0RD0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_493_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LE_1LG0RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_493_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_0LE1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_493_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0RA1LE_0LF1LC_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_493_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_0LG1LE_0LF1RA_0LG---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_493_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RD_0LB1LE_0LF1RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_493_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RE_0LG1LE_0LD1RF_---1LA_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_493_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RC_1LD0RE_---0RF_0LB0LG_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_493_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0LA1LE_0LG1LF_1LG---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_493_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0LG1LE_0LF1RC_0RC1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_493_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1RD1LE_0LF1RC_0RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_493_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_0RE1LF_0LC0RG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_493_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_1RD0LC_1LG0RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_493_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF0LE_1LG1RF_1LF0LA_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_493_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1RC0LB_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_493_22 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_0RF1RE_0LE1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_0LF1LE_0RE1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_493_23 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RE_0LC---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LE_0RC---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_493_24 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD1RC_1LE0RD_0LE0LA_1RG1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD1LC_1RE0LD_0RE0RA_1LG1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
