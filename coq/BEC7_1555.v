(* BEC7_1555.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1555) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1555_00 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LE0LD_1LA---_1RF0RE_1LG1RE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LB_0RE0RD_1RA---_1LF0LE_1RG1LE_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1555_01 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0LC_1LE0LA_1LA---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1555_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_0LG1LA_1RE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1555_03 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RA_1LB1RF_0LB---_1LG0RF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD1LA_1RB1LF_0RB---_1RG0LF_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1555_04 : ~halts (TM_from_str "1RB1LD_1LC0LE_0LF1RA_---1LE_0LB0RF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1555_05 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RA1RD_1LA0LE_0LD1LF_0LC---_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1555_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_0RC1LC_1LB1LF_1LB---_0RA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1555_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LG1LE_0LF---_1RA0LA_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1555_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RG_1LA0LE_0RF1LF_0LD---_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1555_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LA0LF_0RE1LG_0RE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1555_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0LG_1LB1LG_1RC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1555_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG1RE_0LA1LF_---0RD_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1555_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LA0LF_---1RG_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1555_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LF0LE_1RC0LG_1LA---_0RD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1555_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LB0LF_0RB1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1555_15 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_0LG0LE_1LB0LF_0RB1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1555_16 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1RC0LE_0LF1RF_0RB---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1555_17 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RD1LC_1RE0RD_0LA1RF_1RD0LB_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1555_18 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_1RC---_1LA0LE_0RG0RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1RE1LD_1LC---_1RA0RE_0LG0LA_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1555_19 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RC_0RA0LD_1LF0RG_1LG1RE_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LC_0LA0RD_1RF0LG_1RG1LE_0LC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1555_20 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD1LC_0LA0RD_1LF---_1LC0LG_0LB1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1555_21 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RB_1RC0LG_---1LF_1LA0LF_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1555_22 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RB_1LA1LA_1LD---_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1555_23 : ~halts (TM_from_str "1RB1LE_1LB1LC_1RD0LA_0RD0RB_---1LF_0LG1LF_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1555_24 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD0RC_0LA0RB_1LG1LF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.
