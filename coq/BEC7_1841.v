(* BEC7_1841.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1841) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1841_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LA0LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1841_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0RE_0LB0RE_1LA0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1841_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RE0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1841_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LA0LF_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1841_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1RB0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1841_05 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_0LG0LE_1LB0LF_0RB1LE_1RE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1841_06 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1RF_0RB0LE_1LD0LD_1RE0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1LF_0LB0RE_1RD0RD_1LE0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1841_07 : ~halts (TM_from_str "1RB1LE_0LB1RC_0LD1RF_0RG1RE_1LA0RD_---1RC_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_0RD1LF_0LG1LE_1RA0LD_---1LC_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1841_08 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD1RC_0LE---_1LA0RF_0RG1RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_0LD1LC_0RE---_1RA0LF_0LG1LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1841_09 : ~halts (TM_from_str "1RB1LE_0LC---_1LD1RC_1LA0LE_0LF1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1841_10 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0LE1LF_1LA1RF_1RD0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1841_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RC_1LA0RF_1RD0LE_0RC1RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LC_1RA0LF_1LD0RE_0LC1LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1841_12 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1RC0LF_1RD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1841_13 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF1LD_1RA1LF_0LD1LE_1LG1RE_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1841_14 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RC_0LE0RA_0LF0RF_0RA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1841_15 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RB_1LA0LD_0RF0LD_0RA1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LB_1RA0RD_0LF0RD_0LA1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1841_16 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_0LA1LB_1RC0LE_0RG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_0RA1RB_1LC0RE_0LG1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1841_17 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD0RC_0LG0RB_1LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1841_18 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RC_0LD0LA_1RE1RF_1RG1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LC_0RD0RA_1LE1LF_1LG1RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1841_19 : ~halts (TM_from_str "1RB1LF_0LC---_1LA0RD_0RE1RG_1RC1RE_1RC0LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RA0LD_0LE1LG_1LC1LE_1LC0RF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1841_20 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1RD_1LE---_1LA0LF_1LD1LG_1LE0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1841_21 : ~halts (TM_from_str "1RB1LF_0LC1RC_0LE0RD_1RC0RC_1LA1LE_1LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1841_22 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA---_0RG0LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_1841_23 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LE0LD_0RB0RD_1LF---_0LG0LF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1841_24 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LA1LD_1LE1LC_0LF---_0LC0LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G [1] [0] [1;1] [1;1] 5000%N. Qed.
