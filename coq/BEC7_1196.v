(* BEC7_1196.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1196) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1196_00 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_1LE---_1RF0LE_0RF0RA_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1196_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RE1LD_1LC0LC_0LF0RE_1RA1LA_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1196_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LB_0RD0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1196_03 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RC_1RG0LE_0LF1LA_1LD1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1196_04 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_0LE---_1RA1LD_1RA1LG_1LF1RA") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1196_05 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RE1RF_1RB1LF_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1196_06 : ~halts (TM_from_str "1RB0RA_0LB1RC_1RD---_1RE1LF_0LD0RA_1LD0LG_0RE0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1196_07 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LF1RD_0LE0RF_1LG1LB_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1196_08 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1RA1LE_---1RG_0LG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1196_09 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RD1LB_0LD1LE_1LF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1196_10 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1RC_1RG0LE_1LF---_1LD0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1196_11 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD0LB_1RE---_1LF0LG_1RA1LE_0LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1196_12 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1LD_0LC1LF_1RA0LG_1RB0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1196_13 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1RD_1LC0LE_1RA1LF_1LG1LB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1196_14 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF1RD_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1196_15 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF1RD_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1196_16 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_0LC0LE_1RA1LG_1RA1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1196_17 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LD1LB_0LE0LD_1RA0RB_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1196_18 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LE1LD_0LC1LF_1RF1LC_1RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1196_19 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RD1LB_1LE1LD_1RG0LF_1LD0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1196_20 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LB1LF_1LA---_1RA1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1196_21 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG1LD_1RE0LF_1LC1LF_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1196_22 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1RF_1LD1LE_1RC0LE_0LG1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1196_23 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD0LB_1RE0RF_1LF0RA_---1LB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD0RB_1LE0LF_1RF0LA_---1RB_0RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1196_24 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD1LE_1RE---_1LF0LC_1RG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
