(* BEC7_1994.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1994) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1994_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LF0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1994_01 : ~halts (TM_from_str "1RB1LE_0LC0LE_1LF1LD_0RA---_0LB0RF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1994_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD0RF_1LD0LE_1LA0LG_0LG0RA_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B C [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1994_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_0LC1LB_1RF1RE_---1LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_0RC1RB_1LF1LE_---1RG_0RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1994_04 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LC1LD_1RE1RF_---1RF_0RG0RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0RC1RD_1LE1LF_---1LF_0LG0LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1994_05 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RD0LB_0LE1LD_1RF0LE_0RF0RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1994_06 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RC_1LE0LD_0RF0RG_1RC1RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LC_1RE0RD_0LF0LG_1LC1LE_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1994_07 : ~halts (TM_from_str "1RB1LE_1RC0RC_0LD1RC_1RG1RE_1LF0RE_0LF1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_0RD1LC_1LG1LE_1RF0LE_0RF1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1994_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RB1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1994_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LE_1LA0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1994_10 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LE_1LG0LA_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1994_11 : ~halts (TM_from_str "1RB1LF_0LC---_1RD1LC_1RE0RD_1LA0LC_0LG1RG_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1994_12 : ~halts (TM_from_str "1RB1LF_0LC0LF_---1LD_1RE1LD_1RF0RE_0LA0LG_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1994_13 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE1LD_1RA0LA_1LG---_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1994_14 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_0LE1RB_1RA---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1994_15 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_1RC1LC_1LA1LG_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1994_16 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LG_1LE1LF_---0LF_1RC1LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1994_17 : ~halts (TM_from_str "1RB1LF_0RC1RA_0LD0RD_1LE0RB_1RB0LE_0RG1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_0RD0LD_1RE0LB_1LB0RE_0LG1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1994_18 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LF1LD_0RD1LA_1LB0RB_1LG---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1994_19 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1RG1RF_0RB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1LG1LF_0LB0LB_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1994_20 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LE1RD_1RC0RC_0LA0LE_0RB0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LF_1RE1LD_1LC0LC_0RA0RE_0LB0LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1994_21 : ~halts (TM_from_str "1RB1LF_1LC1RF_1RA1RD_1LE1RD_1LA0LE_0RC0RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LF_1LA1LD_1RE1LD_1RA0RE_0LC0LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1994_22 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1LG_0LA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1994_23 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_0RG1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_0LG1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1994_24 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RE_1LA0LD_1RB0RB_1RC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LE_1RA0RD_1LB0LB_1LC0RG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.
