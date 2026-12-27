(* BEC7_2039.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2039) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2039_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LE0LD_1LE---_1LF0LC_1LG0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2039_01 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG1LD_1RE---_0LF1LE_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2039_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RE1LD_0LC0LG_0LB1LF_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2039_03 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1RD_0LB0LE_---1LD_1RA1LF_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2039_04 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB0LG_1RA1LE_0RD1RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2039_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LG_1LF1LC_1RA1LF_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2039_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE0LD_1RF1LG_1RA1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2039_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0RD_1LF0LE_1LD0LG_1LC1LD_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2039_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE1RF_1LF1RC_1RG0LB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE1LF_1RF1LC_1LG0RB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2039_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE1RG_1LF1RF_0RD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE1LG_1RF1LF_0LD0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_2039_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_1LE1LC_1RF---_1RB1LG_1LC0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2039_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RC1RD_0RG1LE_---0LF_1LD0LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LC1LD_0LG1RE_---0RF_1RD0RF_0RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2039_12 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LC_1RF0LE_1RA1LF_0LG0LB_0LB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2039_13 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LD0RG_---1LB_1LF1LE_1RG0LB_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2039_14 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1RF_1LE1RD_0RF0LE_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD1LF_1RE1LD_0LF0RE_0RD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2039_15 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LD_1RA1LC_0LG1LF_0LE0RE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2039_16 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD0LE_1LF1LC_1LD---_1RA1LF_0LE0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1000 *)
Lemma bec7_2039_17 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB0RA_1LA0LE_0LF0LB_1RA1LG_---0LB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2039_18 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_0RD0LE_0LF1LC_1LB---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2039_19 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LF_0RE0LC_1LC---_1LG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2039_20 : ~halts (TM_from_str "1RB0RB_0LC0RA_---1LD_1LE1RB_1RD1LF_1LE0LG_0LF1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2039_21 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LA_1LE1RC_1RB0LF_1LD0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD0RA_1RE1LC_1LB0RF_1RD0RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2039_22 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LF0LD_1LE1RE_1LB1RG_0RD---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RF0RD_1RE1LE_1RB1LG_0LD---_0LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2039_23 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LC1RD_1LF0RE_1LA1RG_1RC1LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_0RC1LD_1RF0LE_1RA1LG_1LC1RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2039_24 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RD0LC_0RE1RD_1LB1RA_1RG0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_1LD0RC_0LE1LD_1RB1LA_1LG0LC_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.
