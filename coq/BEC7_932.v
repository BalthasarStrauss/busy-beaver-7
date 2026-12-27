(* BEC7_932.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 932) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_932_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1LE---_0RB1RE_1RE0LA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_932_01 : ~halts (TM_from_str "1RB0LG_1LC1LG_---0LD_1RE1LA_1RF1LE_0LD0RF_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_932_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_1LE1LD_0LA---_0RB1LE_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_932_03 : ~halts (TM_from_str "1RB0LG_1RC0RG_0LD0RB_1LF1RE_1RD---_1LA0LF_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LG_0RD0LB_1RF1LE_1LD---_1RA0RF_0LD1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_932_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_1RE0LE_1LF1RC_1LA0RD_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_932_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA0LF_1RB1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_932_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0RF_1RC1LD_1RD1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_932_07 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LG_1RF0RC_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_932_08 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1RD_1LE0LG_1RF0LC_1RA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_932_09 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RF1LD_0LE1LG_1RC---_1RA0RG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_932_10 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RE1RD_0LE---_1RA1LF_1RG1LB_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_932_11 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LG1LD_0LE0LF_0LF---_0RC0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_932_12 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LD1LC_1RE1RF_1RA1LF_1LE0LF_---0RE") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_932_13 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LD_1LE0LD_1LF1LC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_932_14 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_0RF1RG_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_932_15 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RA1LF_1LG1LB_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_932_16 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF1LD_0LE0RG_1LC0LD_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_932_17 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RF0LD_0RA1LG_0LB0RF_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_932_18 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0LG0RE_1RF0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_932_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0RB---_1RE1LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_932_20 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_1RC0LE_0RB1LE_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_932_21 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_0LE---_1LF0LG_1RG1LB_1LC0RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat B A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_932_22 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF1LD_1LE1LG_0LB---_1RA1LC_0RG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_932_23 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0RC_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_932_24 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD1LC_1LG1LE_---0LF_1LD0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
