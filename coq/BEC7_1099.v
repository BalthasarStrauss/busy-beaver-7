(* BEC7_1099.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1099) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1099_00 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LA1LF_0RB0RF_0LG---_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B E [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1099_01 : ~halts (TM_from_str "1RB0LC_1LA0LE_0LD1LC_1RA1LG_1RF1LE_0RA0RF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1099_02 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB0RE_0LF1LG_1LA0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1099_03 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1099_04 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RG_1LE0LE_1RF0LD_1LG0RG_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1099_05 : ~halts (TM_from_str "1RB0LC_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1099_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LA1LD_1LA0RE_1RD1RF_0LB0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_0RA1RD_1RA0LE_1LD1LF_0RB0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1099_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RA1LD_1LA1LB_0RB0LF_1LG---_0LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1099_08 : ~halts (TM_from_str "1RB0LD_0LC1LA_1LA1LB_1RE0LG_1RF1LE_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1099_09 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_1RE1LA_1RG0RA_1RB0RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_1LE1RA_1LG0LA_1LB0LB_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1099_10 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD1RB_0RE0LA_1RF1RG_0RG---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RD1LB_0LE0RA_1LF1LG_0LG---_1RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1099_11 : ~halts (TM_from_str "1RB0LD_1RC1LG_1RD---_1LE0RD_0LF1LE_1RC1LB_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1099_12 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RG1LD_1RE1LA_---0LF_1LB0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1099_13 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1LF_1LA1LE_1RC0LD_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1099_14 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1LE---_1LF1RE_1LB0LF_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1RE---_1RF1LE_1RB0RF_0LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1099_15 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_0LC0LA_0RF1RC_1RA0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_0RC0RA_0LF1LC_1LA0LG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1099_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE0LG_1LA1LE_0RB1RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B F [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1099_17 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RB_1LE1RC_0RF0RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LB_1RE1LC_0LF0LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1099_18 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LB0LF_0LG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1099_19 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD1LF_1LA1LE_---1LB_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1099_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RF_1RE0RC_0LF---_0RA1LF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LF_1LE0LC_0RF---_0LA1RF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1099_21 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RA1LD_0LE1LD_1RA0LA_0LG---_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1099_22 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE0RA_0LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1099_23 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE1LB_0LC---_1LA0RE_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1099_24 : ~halts (TM_from_str "1RB0LF_0LC1LG_1RF1LD_0RE1LA_1LB0RE_1RE0LE_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.
