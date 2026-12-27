(* BEC7_359.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 359) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_359_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RB_0LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_359_01 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0LE_0RF1LC_1RD0LC_1RA0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0RE_0LF1RC_1LD0RC_1LA0LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_359_02 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_0RG1LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_359_03 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_1LG1RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_359_04 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0LG0RE_1LD1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_359_05 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1RD_0LD1LB_1LF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_359_06 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LF1LD_1LE---_0LB0LG_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_359_07 : ~halts (TM_from_str "1RB0RA_0LC0RC_0LG1LD_1RE0LF_1LG1LF_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_359_08 : ~halts (TM_from_str "1RB0RA_0LC1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_359_09 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_---0LF_1RB0RG_0LG0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_359_10 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB1RF_1RB1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_359_11 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD---_1LE1LB_0RF0LB_1RG1RF_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RB_1RD---_1RE1RB_0LF0RB_1LG1LF_1RD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_359_12 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE---_1RG1RF_0LB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_359_13 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD1RA_1LB1LE_1LD1LF_1LG0LB_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_359_14 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE0LD_1RG1LF_0LD0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_359_15 : ~halts (TM_from_str "1RB0RA_1LB1RC_0LE1LD_0LF1LC_1LD---_1RG0LG_1RA1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_359_16 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RG_1RE1LF_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_359_17 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RD0LC_1RE1RG_1LF1RF_0RD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_0LD0RC_1LE1LG_1RF1LF_0LD0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_359_18 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RB1LD_0LE0LG_0RB1LE_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_359_19 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RC1LD_0LE1LE_0RB1LG_1RA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_359_20 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB1LC_1RA1LE_0LG0RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_359_21 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_0LE1LB_1RF1LE_0LG1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_359_22 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LG1RD_0LF1LE_---1LD_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_359_23 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RB1LD_0LE1LC_1LF1LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_359_24 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE1LD_0LE---_0RF1LE_1LB0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
