(* BEC7_1461.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1461) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1461_00 : ~halts (TM_from_str "1RB1LC_0LA1RC_0LD0RG_1LE---_1LF0LG_1RB0LF_0RC1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1461_01 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD1RC_0RE0LD_0LC1RB_1LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD1LC_0LE0RD_0RC1LB_1RA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1461_02 : ~halts (TM_from_str "1RB1LC_1LC0LG_1RD0LB_1RE1LD_0LF0RE_0RD0LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1461_03 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LA_1RA1LE_---1LF_1LC0LG_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1461_04 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LA0RD_0RE1RC_1LF1RG_0LF1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_1RA0LD_0LE1LC_1RF1LG_0RF1RC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1461_05 : ~halts (TM_from_str "1RB1LC_1RC---_0RD0RG_1RE1RB_1LF1RE_0LA0LF_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_0LD0LG_1LE1LB_1RF1LE_0RA0RF_0LC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1461_06 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RB1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LB1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1461_07 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0RA_1LE1RD_1LB0LE_1RG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0LA_1RE1LD_1RB0RE_1LG0RC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1461_08 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RE1RD_1RC0LD_0LA0LF_0RG0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1LE1LD_1LC0RD_0RA0RF_0LG0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1461_09 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LA1RC_---0LE_1LF1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1461_10 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LC0LD_1RE1LD_1RA0RF_1RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RC0RD_1LE1RD_1LA0LF_1LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1461_11 : ~halts (TM_from_str "1RB1LD_1RC0LD_0RD0RG_1RE0LA_1LF0RE_0LF1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_0LD0LG_1LE0RA_1RF0LE_0RF1RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1461_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LF0LE_1LB1RF_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1461_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RE_0LA1LC_0LD1RF_0LG---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1461_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0RE_1LE0LF_1LA0RD_1LD0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1461_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RC_1LA0RE_1LG1LF_0LE0RE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1461_16 : ~halts (TM_from_str "1RB1LD_1RC1LA_1RD---_1LE0LD_1RF0RB_0RG0RF_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1461_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---1LE_0LF1LB_0RB0LG_1LC1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1461_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1RC0LF_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1461_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE0LE_0RF0LG_0LD1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1461_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LF1LG_1LB0RA_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1461_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LB0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1461_22 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1RF0LE_1LB0LB_0LB1RG_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1461_23 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_0RF0LE_0LD1RF_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1461_24 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_1RF1LE_0LB---_1LB0LG_0RD1RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.
