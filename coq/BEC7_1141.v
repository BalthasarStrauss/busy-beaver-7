(* BEC7_1141.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1141) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=01 d1=11 *)
Lemma bec7_1141_00 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LF_1LE0RE_---0LA_1LA1LF_1RD0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G E [0;1] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1141_01 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RB_1RF1RB_---1LG_1RC0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1141_02 : ~halts (TM_from_str "1RB1LD_0LC---_1LA1RC_1LE0LE_0LF1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1141_03 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RE_0LA0LD_0RF1RB_1RG1RE_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LE_0RA0RD_0LF1LB_1LG1LE_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1141_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1LG---_0RC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1141_05 : ~halts (TM_from_str "1RB1LD_1LC0LB_1LF0RD_0LB1RE_0LA0RE_1LG---_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1141_06 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LD0LC_1RE1LD_1RF0RG_1LA---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RD0RC_1LE1RD_1LF0LG_1RA---_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1141_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RA1LB_1LE0LD_1LA1LG_1RB0RF_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1141_08 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_1RC0LE_1LB1RF_1LG0LF_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1141_09 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1LG_0LE0LB_1RF1LE_0RF1RC_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1141_10 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_1LE0LB_1RC1LE_---1LG_1RE0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1141_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RC_0LF1LE_1RB1LE_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1141_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LC0LA_1RC1RF_1LD1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1141_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RB_1LB0LE_1LA0LD_1RC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LB_1RB0RE_1RA0RD_1LC1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1141_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0RE_1LG1RF_1LF0LE_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1141_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0RE_0LB0RE_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1141_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1RF0LG_0LG1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1141_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1RC0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1141_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RG0LE_1LA0LF_---1LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1141_19 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_---0LE_1LB1RE_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1141_20 : ~halts (TM_from_str "1RB1LE_0LC---_0RE1RD_1RE0LG_1LF0RC_1RD1LA_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1141_21 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0RE1LF_1LA1RF_1RD0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1141_22 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD1LC_1RE1LG_1LA0LC_1LE0RB_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1141_23 : ~halts (TM_from_str "1RB1LE_0LC1LD_1RD0RC_1LA0LG_0LF---_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1141_24 : ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1RC_---1RA_0LE1LF_1RD1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_1RD1LC_---1LA_0RE1RF_1LD1LG_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
