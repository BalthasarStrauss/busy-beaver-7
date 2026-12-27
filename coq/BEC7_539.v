(* BEC7_539.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 539) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_539_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA1LD_0RE1LB_---0RF_0RE1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_539_01 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LD0LC_0RE0RA_1RG1RF_0RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RD0RC_0LE0LA_1LG1LF_0LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_539_02 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RB_1RE1RC_1LF1RE_0LA0LF_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LB_1LE1LC_1RF1LE_0RA0RF_0LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_539_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_539_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1RC_1LB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_539_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1RD1LF_0LA0LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_539_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1RD_1LF1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_539_07 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD1LC_0RE0RD_0LF1LC_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_539_08 : ~halts (TM_from_str "1RB0RA_0LC0LA_1LE1LD_0LE---_1RF0LG_1RA1LF_1LC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_539_09 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RF_1LF0LG_1RA1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_539_10 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_1LF0RD_0LD0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_539_11 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1RA1LE_0LG1RF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_539_12 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RD1LB_0LE---_1LF1LD_1RA1LF_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_539_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LD_1RF1LG_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_539_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_1LF0LC_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_539_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD0LC_1LE0LG_1RF0LD_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_539_16 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LE1LD_1LC0LB_0RF0LD_---1RA_1LD1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_539_17 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RG1LD_1LE1LB_0LF---_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_539_18 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_0LC0LF_1RA1LE_0LC0RG_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_539_19 : ~halts (TM_from_str "1RB0RA_0LC1LG_---1LD_0LE0LF_0LF---_1RA0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_539_20 : ~halts (TM_from_str "1RB0RA_0LC1LG_---1LD_0LE0RF_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_539_21 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LD1LC_0LE0LF_1LF1LE_1RG1RD_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_539_22 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1LC0RG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_539_23 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1LC0RG_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_539_24 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RC1LF_1RD0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
