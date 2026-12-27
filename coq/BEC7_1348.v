(* BEC7_1348.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1348) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1348_00 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_1RG1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1348_01 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LG_0LD1LF_---0RC_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1348_02 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LE1RC_---0RF_1LA1LG_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1348_03 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RC_0LA1LD_0LB1LF_1RD0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1348_04 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LF_0LF---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1348_05 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA0LA_---0LG_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1348_06 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LG_1LE0LB_0LF1LC_1LA1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1348_07 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD0LE_1LE---_1RA1LC_1LA0LA_1LE0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1348_08 : ~halts (TM_from_str "1RB1LF_0RC1RD_0RD---_1RE0RG_1LA1LE_0LF0LE_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_0LD---_1LE0LG_1RA1RE_0RF0RE_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1348_09 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD1LC_1RE0RD_0LF1LB_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1348_10 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1348_11 : ~halts (TM_from_str "1RB1LF_1LC1LC_1RD1LC_1RE0RD_0LF1RG_0LA1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1348_12 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_0LE1RG_0RF0RE_1LB0RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_0RE1LG_0LF0LE_1RB0LB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1348_13 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LG1RF_1RG0RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RG1LF_1LG0LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1348_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA---_0RB1LC_1LG0LG_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1348_15 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RE_0LE1RE_1LA0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1348_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LF_1RE1RB_0LC1RE_1LA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1348_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RB_1LE0LF_---1RF_1LA1LG_0LD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1348_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE0LF_---1RF_1LA1LD_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1348_19 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0RC_0LE0RE_---1LA_0LG1RG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1348_20 : ~halts (TM_from_str "1RB1LG_0LB0LC_1LD1RF_1LE1RG_0RC0LE_---0RA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0RC_1RD1LF_1RE1LG_0LC0RE_---0LA_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1348_21 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LE0LD_1RE---_0RF0RB_1LF0LG_1LA1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat G E B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1348_22 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RE_1LE---_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1348_23 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1RE0LD_0LF1LD_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1348_24 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD1RF_1LE---_0LA0LE_1RE1RB_1LA0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.
