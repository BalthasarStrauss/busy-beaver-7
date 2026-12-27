(* BEC7_1428.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1428) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1428_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_0RE1LA_1RF1RE_1LD0RC_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_0LE1RA_1LF1LE_1RD0LC_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1428_01 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1RE1RD_1LF0RD_1LG1LA_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LE_1LE1LD_1RF0LD_1RG1RA_0LE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1428_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE1LD_0LB1LF_0RB1RA_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1428_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LC_0RD1RE_0LE1LF_0LA0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1428_04 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LD0LC_1RE1LC_0RF0RG_1RA0RE_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C F A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1428_05 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0RB_1LD0LE_---1LF_1LG0LA_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1428_06 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0RB_1LD0LE_---1LF_1LG0RG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1428_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_0LD---_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1428_08 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1428_09 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF0LE_1LD1LC_1RC1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1428_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LF0LA_0LA1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1428_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_0RF1LE_1RF0LA_0LD1RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1428_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0LC_1LF0RD_0LA1LE_---1LA") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1428_13 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LG_1RF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=10 *)
Lemma bec7_1428_14 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1RA_0LE---_1LF0LE_1LG1LE_0RC0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1428_15 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RF1LD_0LE0RF_1LC0LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1428_16 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LG_1RF0LD_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1428_17 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LG_1RF0LD_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_1428_18 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_1LE1LC_0LF---_1RG0LF_0LD1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1428_19 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD0LC_1LE0LG_1LF0LD_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1428_20 : ~halts (TM_from_str "1RB0RA_0LC0RC_0LF1LD_0LE0LG_1RC1LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1428_21 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RE_0LF1LG_0LG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1428_22 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1RE1RB_0LF1LE_0LG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1428_23 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1RE1RG_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1428_24 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LD1LB_0LE0LD_1RA1LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
