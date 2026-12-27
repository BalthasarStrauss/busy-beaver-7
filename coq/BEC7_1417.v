(* BEC7_1417.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1417) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1417_00 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LD0LC_1RE0RB_1RF1RG_0LG0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RD0RC_1LE0LB_1LF1LG_0RG0LE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1417_01 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RA_0LD1LE_1RE1LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1417_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LG1LE_0LF---_1RC0LA_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1417_03 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0RC_0LE1LD_0RC0LF_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1417_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1RB0LF_1LG0RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1417_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LF0LG_1LA1RF_---1LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1417_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LG0LF_1LG---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1417_07 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_0RB0LE_1LA0LG_1RC1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1417_08 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0LF1LE_1RD0LB_1RG---_1LB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1417_09 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD0RC_0LE0LA_1LF---_1LA1LD_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1417_10 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD1LC_1RE1LC_1LA0LG_1LE0RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1417_11 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RD0RC_1LA0LG_0LD---_1RC1LF_0LD0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1417_12 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RC_1LA---_1RB0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1LC_1RA---_1LB0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1417_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LE0RD_0RF1LF_0LG0LC_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1417_14 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LE_1LF0RA_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1417_15 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LF0LD_1RE1LC_1LA---_1RG1RF_1RB1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1417_16 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LF1LD_0LE0RA_1LC0LG_1RA1LA_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1417_17 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LF0LD_1RE0LC_1LA0RB_1RG---_1LD1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1417_18 : ~halts (TM_from_str "1RB1LE_1LC1LA_1LD1LC_1RE0LC_1LB0RF_0RG1RD_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1417_19 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LD1RC_1LG0LE_---1LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1417_20 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1LD_1LF1RD_0LG---_0LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1417_21 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_1RB0LA_1LF1RE_1LA0LD_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1417_22 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA1LB_0LG0RF_1RC1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1417_23 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD0RC_0LG0RB_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1417_24 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1LE_1LF1LD_0LG1RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
