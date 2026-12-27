(* BEC7_1878.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1878) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1878_00 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF1RA_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1878_01 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF---_1RE0LG_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1878_02 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LD1LD_0LE0LF_1RC---_1RA0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1878_03 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LG1LD_1RE0LF_1RC1LF_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1878_04 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_---0LF_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1878_05 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LE0LF_0LG0RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1878_06 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RE1LF_0LC1RA_0LG0LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_1878_07 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1LD_1LE0RF_1LC---_1RB1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1878_08 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LG1LD_0LE0RC_1LF0LC_1RA1LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1878_09 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LG1LF_1RE1RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1878_10 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD1RG_1RE0LB_1LB0RD_0LB1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD1LG_1LE0RB_1RB0LD_0RB1RE_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1878_11 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LF_1LG1LF_0LD0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1878_12 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0RF1LF_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1878_13 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF0RD_1LE1LD_0LB0RG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1878_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LF1LD_0LE---_0RB1LG_1RA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1878_15 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0RD_1LG1LE_1LF---_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1878_16 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LC1RG_1RF---_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1878_17 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RC1LD_0LB1RE_1RA1LE_0LG0RE_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1878_18 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB0RE_1RA1LE_0LB1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1878_19 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1RD_0LB0LE_---1LD_1RA1LF_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1878_20 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1LD_0LE0LB_1LC0LD_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1878_21 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RE0LD_0LC1RC_1LB0RF_0RG1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LE0RD_0RC1LC_1RB0LF_0LG1LA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1878_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE1RF_1LF1RC_1RG0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE1LF_1RF1LC_1LG0RB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1878_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE1LD_0LC0LG_1LF0LC_1RA1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1878_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1RB1LE_1LF0LE_1LD1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.
