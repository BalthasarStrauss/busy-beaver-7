(* BEC7_488.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 488) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_488_00 : ~halts (TM_from_str "1RB0LG_1LC1LG_---0LD_0LE0RD_1RF1LA_1RD1LF_1RF0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_488_01 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RE1LD_0LC0LB_0LF0RG_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_488_02 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE0LD_1RC---_1LG0LF_1LE0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_488_03 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1LD_0LE1LF_1RA---_1RB0RG_0LG0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_488_04 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1RE1RB_0LF1LE_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_488_05 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF1LD_1LE0LG_1LC1LC_---1RA_0LD---") c0.
Proof. solve_bec7_vm 1000%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_488_06 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LE1LD_0LC1LF_1RA1LC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_488_07 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE1RF_1RD1LB_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_488_08 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RE0LG_1RA1LF_1LE0LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_488_09 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB0RD_1LD0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_488_10 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1LD_0LE0LG_0RB1LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_488_11 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RE0LD_1LC1RC_---1RF_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_488_12 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0LA_1LE0LC_1RG0LF_0LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_488_13 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RC0RG_0LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_488_14 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1RF_1RA1LE_0LG---_0RE0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_488_15 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LB_1RE---_1LF0LF_1RG1LE_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_488_16 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LA0LD_1LE0LG_0RB1LE_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_488_17 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LG_0LD0RC_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_488_18 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0RG0RE_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_488_19 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE1LE_0RB1LG_1RA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_488_20 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LG0RE_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_488_21 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RB_0RB1LE_1RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_488_22 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RF_1LB1RD_1RG---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LF_1RB1LD_1LG---_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_488_23 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RG_1LB0RF_1RG1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LG_1RB0LF_1LG1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_488_24 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE0LD_1RA1LG_1LE0LF_1RA1LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
