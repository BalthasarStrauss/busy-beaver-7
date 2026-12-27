(* BEC7_2082.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2082) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2082_00 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD0RB_1RE0LA_1LF---_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD0LB_1LE0RA_1RF---_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2082_01 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD0RB_1RE0LA_1LF1RE_1LC0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD0LB_1LE0RA_1RF1LE_1RC0RF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_2082_02 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0RE_1LE0LD_1LF1LC_1RA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2082_03 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LA0LG_1LE---_1RC0LF_1LD1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_2082_04 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1LF1LG_0RD0LB_1RA---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat B A (@nil Sym) (@nil Sym) [0;0;1;0] [0;0;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2082_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_0RG---_0LC0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2082_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_0RG---_0LC1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2082_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0LF_1RA1LE_0RG---_1LF0RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2082_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF1LD_0LE0RF_1LC1LG_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2082_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LB---_1RE1LF_1LE1RA_0LD0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2082_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE0LG_0RB1LE_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2082_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1LA_0RB1LE_1RE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2082_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_0RB1LE_---1RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2082_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RG_1LB0RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LG_1RB0LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2082_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE---_1LC0LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2082_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG1RD_1LG0LE_0LD1LF_0LC---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2082_16 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RC1LB_1RB0LE_1LF---_1RG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_2082_17 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD1RC_0RE0LD_0LB1RF_0LA1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1RD1LC_0LE0RD_0RB1LF_0RA1LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2082_18 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE---_1RA1LE_0LG0RB_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2082_19 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RG1LD_0LE---_1LF0LE_1LB1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2082_20 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB---_1RA1LE_1RG0RE_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2082_21 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB---_1RA1LE_1RF0LG_0RE0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2082_22 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB---_1RA1LE_1RG1RA_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2082_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE0LD_1LF1LG_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2082_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE1RF_1LF1RC_1RA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE1LF_1RF1LC_1LA0RG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
