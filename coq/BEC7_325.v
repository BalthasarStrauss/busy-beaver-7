(* BEC7_325.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 325) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_325_00 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1LE---_1RA1LE_0LG0RE_1LD1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_325_01 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_1RG0RE_0LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_325_02 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LF1LD_0LE---_1LF1LC_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_325_03 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF0LD_1RE---_0RB0LC_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_325_04 : ~halts (TM_from_str "1RB0RA_0LC0RC_0LG1LD_1RE0LF_1RC1LF_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_325_05 : ~halts (TM_from_str "1RB0RA_0LC0RD_1LD1LB_1LE1RB_1LF---_1LG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_325_06 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LE1LD_0LC0LB_1LF---_1RA1LF_0LG0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_325_07 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF0LB_0LG---_1RA0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_325_08 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LF1LD_0LE0LF_0LF---_1RA1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_325_09 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA1LD_0LE0LF_0LF---_0RB1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_325_10 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RC1RG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_325_11 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RA1LD_1LE---_0LF0RF_0LG1LF_1RC1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_325_12 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD1LG_1LE---_1RG0LF_0LB0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_325_13 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD1RB_1LE1RA_1LF0LD_0LA---_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_325_14 : ~halts (TM_from_str "1RB0RA_0RC0RE_1RD---_1LE0LF_1RD0LD_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_325_15 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE1LG_1LA1LF_1RF1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_325_16 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1RF_1LE1RG_1RB0LE_0LA0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1LF_1RE1LG_1LB0RE_0RA0LD_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_325_17 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RE1LD_0LB0RG_1RG1LF_1LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_325_18 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF---_1RA1LG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_325_19 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LF1LD_0LE---_1LC1LG_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_325_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE0LD_1LB0LG_1LF0LF_1RA1LE_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_325_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD1LC_1RE---_1RB1LF_1LG0LF_1LE1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_325_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LC_1LF1LE_1LD0LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_325_23 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_0LB0LG_1RF---_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_325_24 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RG1LD_1LE0LE_0RF1LE_---0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
