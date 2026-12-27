(* BEC7_768.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 768) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_768_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0RB1LD_1RE1LF_---1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_768_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_1LC1LE_1RF0RB_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_768_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RD0LD_1LE1LF_1LC0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_768_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_1LE1RF_1RB---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_768_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RE1LD_1LC0LE_1RF1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_768_05 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LB0LG_1RA1LE_0LD1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_768_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RD1LB_1RF0LE_1LD---_1RA1LF_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=011 *)
Lemma bec7_768_07 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_1LE---_0LC0RB_1RE0LB_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RF0RD_1RE---_0RC0LB_1LE0RB_0LA1RG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat A D (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_768_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RE0LD_1LB0LE_1LF0LF_1RA1LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_768_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1LE0LD_1LF1LG_1RB1LD_---1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_768_10 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LG1LD_0LE0LG_1LF1RC_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_768_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD1LB_1RG1LE_1LD0LF_1LE0LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_768_12 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_1RA1LE_1LD0LF_1LD0LC_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_768_13 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LC0LD_1LG1LE_0LF0LD_0LG---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_768_14 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD---_1RE1RD_1LF0RA_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD---_1LE1LD_1RF0LA_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_768_15 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RG_1LE---_0LF0LE_0RB0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LG_1RE---_0RF0RE_0LB0RD_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_768_16 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA1LE_0RF0LA_1RD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_768_17 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RE0LD_0LC1LD_1RF---_1LG1RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1LE0RD_0RC1RD_1LF---_1RG1LA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_768_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE0LE_1RG0RF_1RE1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE0RE_1LG0LF_1LE1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_768_19 : ~halts (TM_from_str "1RB0RB_1RC0RD_1RD---_1LE1RD_0LF0LE_1RG1LF_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LD_1LD---_1RE1LD_0RF0RE_1LG1RF_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_768_20 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD---_1LE1RG_1LF1RE_0RD0LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LA_1LD---_1RE1LG_1RF1LE_0LD0RF_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_768_21 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1LE_0LG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1RE_0RG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_768_22 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_0RD0LE_0LF1LC_1LB1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_768_23 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LF1LE_---1LC_1LB0RE_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_768_24 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_0RF0LE_0LG1LC_---0LE_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
