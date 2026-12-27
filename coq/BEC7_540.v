(* BEC7_540.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 540) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_540_00 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LG_1LE1LF_---0LF_1RC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_540_01 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RF_1LB1LF_0LB0LA_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LF_1RB1RF_0RB0RA_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_540_02 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD1LE_1LE---_1LF0LC_1LG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_540_03 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0LG_1LE1LF_---0LF_1RC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_540_04 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD1RB_1LD1LE_1RF---_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_540_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1RF_1RA1LE_0LG---_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_540_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF1LD_0LE0RF_1LC0LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_540_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LA1LD_0LE0LG_0RB1LE_1RA1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_540_08 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0LC_0RE1LC_---1RF_1LB1RG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1RD0RC_0LE1RC_---1LF_1RB1LG_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_540_09 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RB1LD_0LE1LG_0RB1LE_1RA1LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_540_10 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB0RA_1RA1LE_0LG0RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_540_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0LE0RB_0LF0RB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_540_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_1RC0LE_0RB1LE_1RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_540_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF1LD_0LE0LG_1LB0LE_1RA1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_540_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_0LC1LE_1LC0RG_---1LE_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1LA0RD_0RC1RE_1RC0LG_---1RE_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_540_15 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LA0LD_0LE0LF_1RA---_0RE0LG_1RE1LB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat B A (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_540_16 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LE0LD_1LB0LB_1RF---_1RA1LF_1RC0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_540_17 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RF0LD_1LE---_1LC0LG_1RA1LF_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_540_18 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE0LG_1LF1LG_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_540_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RA1LD_1LE0RF_0LC0LG_1RD0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LA1RD_1RE0LF_0RC0RG_1LD0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_540_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LE_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_540_21 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RF1LD_0LE0LG_1LB0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_540_22 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LE0RD_0LF0RB_0LD0LG_1RA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_540_23 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RC1LD_0LE1RF_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_540_24 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0RF_1LE1LD_1RF0LC_0RG1RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
