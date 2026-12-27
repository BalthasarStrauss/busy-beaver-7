(* BEC7_053.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 53) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_053_00 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD0RC_1RE---_0LA1LE_0LB1LG_0LD0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_053_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LB_0LG1RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_053_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_053_03 : ~halts (TM_from_str "1RB0LF_1RC1LF_0LD0RA_0LF1LE_---1LC_1LG0RC_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_053_04 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD1RB_1LE0RD_0LE0LA_---1LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD1LB_1RE0LD_0RE0RA_---1RA_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_053_05 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LD1LB_1LA0LB_1RF0LE_0RF0RA_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_053_06 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LC_0LB0RD_0LF1LC_1RD0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_053_07 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RF_1RE0LG_1LF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LF_1LE0RG_1RF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_053_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE0LD_1RA1LF_0RB0LD_0LG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_053_09 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LD0LC_0RE0LC_1RA1RF_0RA---_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RD0RC_0LE0RC_1LA1LF_0LA---_0LD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_053_10 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1RB_0RB0LE_0LF0LD_0RG0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1LB_0LB0RE_0RF0RD_0LG0RA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_053_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0LC_1LA1LF_0LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_053_12 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0LE_1LE1RA_1RF0LG_1RA1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_053_13 : ~halts (TM_from_str "1RB0RA_0LC0LB_1LE0RD_1RC1RC_1LG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_053_14 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RE_0RD0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_053_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1LC_0LE---_1RF0LE_0LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_053_16 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD0LB_1RE---_1LF0LG_1RB1LE_0LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_053_17 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LG1LD_0LE0RF_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_053_18 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1LD_0LC1LF_1RA0LG_0RF0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_053_19 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE0RE_0LF1LC_0LG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_053_20 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LG1LD_0LE0LF_0LF---_0RC0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_053_21 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1LB1RG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_053_22 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_1RF1LC_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_053_23 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LB1RD_1RE0RG_1LF0RA_0LB1LB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RB1LD_1LE0LG_1RF0LA_0RB1RB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_053_24 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LD_1LE0LD_1RF1LC_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
