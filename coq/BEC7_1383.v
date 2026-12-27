(* BEC7_1383.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1383) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1383_00 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LF1LE_0LB---_1LG0LA_1RC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1383_01 : ~halts (TM_from_str "1RB1LD_1RC0LD_0RD---_1RE0LA_1RF1LE_0LG0RF_1RE1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1383_02 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_1LF1LC_0RC0RD_1RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1383_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LG1LE_0RF0RA_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1383_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RE_0LA1LC_0LG1RF_0LC---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1383_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LG0LA_1RC1RF_1LE1LD_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1383_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LB0LF_0RD1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1383_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LA0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1383_08 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0RB0LE_0LF1RD_1RA---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1383_09 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LG1LE_0LF---_1RC0LA_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1383_10 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD0RC_1LE1RB_0LG1RF_---0LA_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1383_11 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD1RE_1LB1LA_0LA0RG_---0LD_0LE0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1383_12 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0RE0LF_1RB0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=10 *)
Lemma bec7_1383_13 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RB_0LA1RF_0LE0LF_0RG1LF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LB_0RA1LF_0RE0RF_0LG1RF_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E F [0;1] [0;0] [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1383_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LE1RD_1RC0RB_1LA1LF_0LG0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1383_15 : ~halts (TM_from_str "1RB1LE_1LC1RA_---0LD_1RE1LD_1LB1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1383_16 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RD0LC_0LE0RF_1LB0RD_1RB1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LD0RC_0RE0LF_1RB0LD_1LB1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1383_17 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD1RC_0RB0LD_1LA0RF_1RB0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RD1LC_0LB0RD_1RA0LF_1LB0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1383_18 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RG_1LA0LE_1LD0LF_0LD1RC_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1383_19 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_1LA1LB_1LA1RC_---1RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0RA_1RA1RB_1RA1LC_---1LG_1LB0LG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [1;1;0;0] [0;1;0;0] [1;1;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1383_20 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RF0LA_1LF0LE_1LG0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1383_21 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_0LF0RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1383_22 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA---_1RF1RB_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0LC_1RA---_1LF1LB_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1383_23 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD1LB_0LG0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1383_24 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD1RF_---1RA_1LA0LE_1RG0RF_0LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F G [0] [1] [0;1] [1;1] 5000%N. Qed.
