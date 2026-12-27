(* BEC7_1023.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1023) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1023_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE1RD_0RB0RD_0LE0LA_---1RB_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1RE1LD_0LB0LD_0RE0RA_---1LB_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1023_01 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD0RF_0RE---_1RF0LA_1LA0RE_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1LD0LF_0LE---_1LF0RA_1RA0LE_0RA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LD_0RC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF1LE_0LA0LF_0RG---_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1023_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_0RG0LF_1LC0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_05 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD0RB_1RE---_1LF1RE_0LA0LF_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LA_0LD0LB_1LE---_1RF1LE_0RA0RF_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1023_06 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LE_1RF1LC_1LD1LA_0RA0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_07 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0LE_1LE0LG_1RF0LG_1RA1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_08 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RG_1LE0LD_1LF0RB_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_09 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_0LE1RF_1RC---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1023_10 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_1RE---_1RA1LF_1RA1LF_0LC0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1023_11 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0RE0LB_1LF1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1023_12 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0LE0LB_1LF1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RF1LD_0LE1LG_0LB0LE_1RA1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD0LC_1LE1LG_1LF0LD_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1023_15 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LF_0LF---_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1023_16 : ~halts (TM_from_str "1RB0RA_0LC1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1023_17 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1RE1LB_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_18 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_0LC0LE_1RA1LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_19 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_0LC0LE_1RA1LG_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_1023_20 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RD1LB_1LE1LD_1RF0LE_0LD1RA_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1023_21 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LG1LD_1LE1RG_1LF---_0RB0LF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1023_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1LD_0LE0LG_0RB0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1023_23 : ~halts (TM_from_str "1RB0RA_0LC1RC_1LG1LD_1LE0LF_0LF---_1RA0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1023_24 : ~halts (TM_from_str "1RB0RA_0LC1RC_1RE0LD_1LC0RF_---1RF_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.
