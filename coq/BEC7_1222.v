(* BEC7_1222.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1222) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LA_0LE0LA_1LF1LD_1LG0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1222_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RE_0LE0LA_0LA0LF_1LG---_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1222_02 : ~halts (TM_from_str "1RB1LA_0RC0RG_0LD1LC_1LE---_0LE1LF_1RF1RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_0RD1RC_1RE---_0RE1RF_1LF1LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_03 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF1RA_1RE1LD_0RB0RE_1LG0LA_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_04 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG1LD_0RB---_1RF1LE_0RB0RF_0LE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_05 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA0LD_0LE1LF_1RC---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_06 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA0LD_0RE0LG_0RB0RE_1RE1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_07 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE1LG_0RB0RE_1RE1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1RC_0LE0LD_1RF0RG_1RE---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1LC_0RE0RD_1LF0LG_1LE---_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1222_09 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1LE0LG_1RF0LE_0RF0RB_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1222_10 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG0LD_1LE0RB_1RF0LE_0RF1RD_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1222_11 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0RG_1LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1222_12 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0RE1LG_0RE0RB_1RE0LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_13 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE1LD_0LE---_0RB0LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_14 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LC1LA_1RF0RE_0LD1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_0RC1RA_1LF0LE_0RD1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_15 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD1RG_1RE1RD_1LF0RE_0LF0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD1LG_1LE1LD_1RF0LE_0RF0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1222_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LG0RE_1LG0LF_0RG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1222_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LA1LC_0LF0RA_0LG1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1222_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1RA1LE_0LF0RA_1LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1222_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1RA0LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1222_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_0RB1LE_0LF1RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1222_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG0RE_0LF---_1LC---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1222_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LF_1LG1LE_0LF1RA_0LC1LA_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1222_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RA_---1LE_0LF1RE_1LA0LG_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1222_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LF1LE_0LF0RA_1LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
