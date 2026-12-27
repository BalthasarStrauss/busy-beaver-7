(* BEC7_665.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 665) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_665_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RG1LD_1LE1LB_1RB---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_665_01 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0LA1LE_1LF0RF_0LA1LF_0LB1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_665_02 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1RB_1RE---_1LF1RE_0LA0LF_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_0LD1LB_1LE---_1RF1LE_0RA0RF_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_665_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_665_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RF1LE_1LF0LA_1RC---_0RB1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_665_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LC---_0LA1LG_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_665_06 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0RD_0LE0RC_1LF---_1LA1LF_1LD0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_665_07 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD0RB_1LA1LD_0LF0RE_1RB---_0LD1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_665_08 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_665_09 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0LG0RE_0RB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_665_10 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0LG0RE_0RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_665_11 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LG1LD_0LE0LF_0LF---_1RA0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_665_12 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LE1LD_0LC0LD_1LF---_1RA1LF_0LG0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_665_13 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE0LD_1RE1LE_1RA0LF_1LC0LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_665_14 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RF0LD_1LA0LF_---1LB_1RG0LA_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_665_15 : ~halts (TM_from_str "1RB0RA_0LC1LG_---1LD_0LE0LG_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_665_16 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LG1LD_0LE0LF_0LF---_1RA0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_665_17 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LD1LC_1RE1LF_---1RA_0LF0LC_---0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_665_18 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LD_1LE0LG_1LF1LC_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_665_19 : ~halts (TM_from_str "1RB0RA_0RC1RE_1RD1LC_1LB0RA_1LD0LF_0LE0LG_1LE---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E A (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_665_20 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LC0LD_0LE0LF_1RA1LF_1LE0LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_665_21 : ~halts (TM_from_str "1RB0RA_1LB1LC_0LD1RF_1RE1LD_1LF1RF_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_665_22 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0LF_1RA1LE_0RG---_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_665_23 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_0RG---_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_665_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1LF_1RA1LE_0RF0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
