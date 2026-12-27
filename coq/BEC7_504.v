(* BEC7_504.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 504) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_504_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_0RB1LE_0RF1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_504_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0RD0LE_1LB---_1RA1LF_0LB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_504_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RG1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LG1LC_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_504_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RG_1LF0RD_1LC0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LG_1RF0LD_1RC0LB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_504_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG0LD_1RE---_1LE0LF_1RA1LF_1LE1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_504_05 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RC1LD_0LE0LF_1RF---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_504_06 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_0RB1LE_1RF1LD_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_504_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_1RE0LE_1RC1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_504_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LE0LD_1RE---_1LE0LF_1RA1LF_1LB0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_504_09 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB0LG_1RA1LE_1RC1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_504_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE0RG_1RF1RC_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE0LG_1LF1LC_1LG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_504_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1LD_1LE1RG_0LF---_1LG0LF_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_504_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_0LG1LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_504_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_1LB0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_504_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF1LD_0LE0RC_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_504_15 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RF1LD_0LE0LG_1LB0LE_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_504_16 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD1LD_0LE1LF_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_504_17 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0LG_0LB0LE_1LF1LC_1RA1LE_0LD0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_504_18 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RG_1LE0RD_0LE1LA_1LE1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1LG_1RE0LD_0RE1RA_1RE1RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_504_19 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1RF1RC_1LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_504_20 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LE_0LC0RA_1LC0LF_0RD0LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_504_21 : ~halts (TM_from_str "1RB0RB_0LC1RE_0RD1LC_1RA0LB_0RF0RE_1RG---_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LE_0LD1RC_1LA0RB_0LF0LE_1LG---_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_504_22 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LE_1LE0RE_0LG0LF_1LC0RC_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_504_23 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD1RC_1LB---_0LE1LF_1RA1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD1LC_1RB---_0RE1RF_1LA1LG_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_504_24 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD0LG_1LF0LE_1LC0LD_1RF0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD0RG_1RF0RE_1RC0RD_1LF0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
