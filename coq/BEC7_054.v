(* BEC7_054.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 54) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_054_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RF---_0RG1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_054_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF0LG_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_054_02 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1RF_1RA1LE_1LG---_0LC0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_054_03 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1RG1LE_---1LD") c0.
Proof. solve_bec7_vm 1000%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_054_04 : ~halts (TM_from_str "1RB0RA_1LC0LF_0RD0LC_1RE1RG_1LB1RC_1LC1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_0LD0RC_1LE1LG_1RB1LC_1RC1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_054_05 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB0RE_1RA1LE_0LB0LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_054_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB0RE_1RA1LE_0LB1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_054_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RG1LD_0RE---_1RA1LF_0LB0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_054_08 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LG0LD_1RE0RB_1LE0LF_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_054_09 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE---_1LB0LG_1RA1LF_1LB1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_054_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE0RG_1RF0RG_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE0LG_1LF0LG_1LG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_054_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE0LG_1RF1LG_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_054_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE0RG_1LF1RC_---0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE0LG_1RF1LC_---0RB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_054_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0RE0LF_1LF0RD_1LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0LE0RF_1RF0LD_1RA0RG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_054_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_0LE1LD_1RF1RG_1RA---_0LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_054_15 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LG0LD_1LE1LF_1RA0LF_1RA1LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_0RG0RD_1RE1RF_1LA0RF_1LA1RC_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B C (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;1;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_054_16 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD1RE_1RA1LC_1LG0LF_---1LE_0LD0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_054_17 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LA1LD_1LE---_0LB1RF_1RB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_054_18 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LD_1RD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_054_19 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LG_---0RF_1RG1RD_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RG_---0LF_1LG1LD_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=10 d1=11 *)
Lemma bec7_054_20 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RA0LD_---0LG_---0RB") c0.
Proof. solve_bec7_vm 1000%N 0%nat D B B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_054_21 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD---_1LE1RG_1LF1RE_0RD0LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LA_1LD---_1RE1LG_1RF1LE_0LD0RF_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_054_22 : ~halts (TM_from_str "1RB0RC_0RC0RA_1RD1RA_1LE---_1LF1RE_0LG0LF_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_1LD1LA_1RE---_1RF1LE_0RG0RF_0LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_054_23 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1RD_0RE0LC_1LF0RD_0LF1LG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LA1LD_0LE0RC_1RF0LD_0RF1RG_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_054_24 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD1RB_0RE0LD_1LC1RF_1RA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD1LB_0LE0RD_1RC1LF_1LA1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.
