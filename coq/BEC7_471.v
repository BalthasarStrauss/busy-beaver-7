(* BEC7_471.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 471) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_471_00 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LD1LC_1RE0LA_1RF1RA_0LE0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_471_01 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RD1LD_0LE1LB_1RA---_0RB0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_471_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0LD_1RA1LB_1LA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_471_03 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_1LE1LD_0LF1RA_0RB---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_471_04 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LG_1RE---_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD1RG_1LE---_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_471_05 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_0LC1RB_1RF1LG_1RA0RF_0LC1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_471_06 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1RD1LF_1RC0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_471_07 : ~halts (TM_from_str "1RB0LG_1LC1RG_0LD0LC_1RE0LG_0RF---_0RB1RA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LG_0RD0RC_1LE0RG_0LF---_0LB1LA_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_471_08 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD0RF_1LE0RD_0LE1RF_0LA---_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_0LD0LF_1RE0LD_0RE1LF_0RA---_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_471_09 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LC_0RD0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_471_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_1RE0LC_0LF1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_471_11 : ~halts (TM_from_str "1RB0RA_0LB1RC_1RD1LF_0RE0RA_1LF---_1LC0LG_0RG0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_471_12 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LE1LD_0LC0LD_1LF0RG_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_471_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RD1LD_0LE---_1LF0LC_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_471_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RD1LD_0LE---_1LF0LE_1RG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_471_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RF1LD_0LE1LG_0LB0LE_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_471_16 : ~halts (TM_from_str "1RB0RA_0LC1RA_0RD1LD_1LE---_1LF0LB_1LG1LE_0RB0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_471_17 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LA1LD_1RB1LE_1LF0LE_1LC1LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_471_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1RD_1LE1LG_0RB1LC_1RE---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat D A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_471_19 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LG1LD_0LE0RC_1LF0LC_1RA1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_471_20 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RA1LD_1LE---_0LF0LA_0LG1LF_1RC1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_471_21 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LC0LD_1RB1LD_1LE0LF_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_471_22 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LD_1LE0LD_1LF1LC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_471_23 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0RE_1LE0LD_1LF1LC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_471_24 : ~halts (TM_from_str "1RB0RA_1LB1LC_0LD0RG_1LE0LC_1RF1LC_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
