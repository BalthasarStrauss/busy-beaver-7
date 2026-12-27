(* BEC7_1993.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1993) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1993_00 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD1LE_1LA0LG_1RF1LE_0RB0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1993_01 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LB1LA_1RF---_0RG0RF_1RB1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1993_02 : ~halts (TM_from_str "1RB1LC_1LA0LF_1RD---_1LE0RD_0LF1LG_0RC0LC_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1993_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LC_0LF0RB_1RF0RG_1LC1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RC_0RF0LB_1LF0LG_1RC1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1993_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_1LE---_1RF0LE_0RF0RB_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1993_05 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RC1RD_0RG0RE_1LF0RE_0LF0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_1LC1LD_0LG0LE_1RF0LE_0RF0RA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1993_06 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_0LE0RF_0LA0LE_0RG0RD_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1993_07 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LC_1RE1RA_0LF1RF_---1LG_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_0LD0RC_1LE1LA_0RF1LF_---1RG_1RD0RD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B C (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1993_08 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RF_0LA1LE_0LG1RF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1993_09 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD---_1LA0LD_1RB0RF_1RG0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LE_0RD---_1RA0RD_1LB0LF_1LG0LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1993_10 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD---_1LB0RF_0LB0LE_1RA0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD---_1RB0LF_0RB0RE_1LA0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1993_11 : ~halts (TM_from_str "1RB1LD_0RC1RD_0LC1LA_0RE1RG_1RF---_0LD1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LD_0RC1RA_0LE1LG_1LF---_0RD1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1993_12 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LD0LC_0RE0LB_1RF0RC_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RD0RC_0LE0RB_1LF0LC_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1993_13 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_1LB1LC_1LB0LB_0RC0RG_---1RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1993_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_---1RE_1LB1LF_1LB1LC_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1993_15 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_1LE0LB_1RC1LE_---1LG_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1993_16 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_1LB1LE_1LA---_1LB0LB_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1993_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LC_0LF1RG_0RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1993_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG1RF_0LC---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG1LF_0RC---_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1993_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RE_1LA0LD_0LF0RB_---0LG_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1993_20 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_0LG1LA_1LG0RF_1RE1RF_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA---_0RG1RA_1RG0LF_1LE1LF_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1993_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_0RF0LG_1RG1LA_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1993_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RB0LF_1LG1LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1993_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_1RD1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1993_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LF0LG_1RB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
