(* BEC7_1126.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1126) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1126_00 : ~halts (TM_from_str "1RB1LE_1RC1LC_1RD1LF_1LE0RD_0LB1LE_1RA0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1126_01 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RD1LC_---1RE_1LA0RF_0RG1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RB_1LD1RC_---1LE_1RA0LF_0LG1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1126_02 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LF_1RA---_1LA0LG_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1126_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LE1RD_0RC0RG_0LF1LA_1RA0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RE1LD_0LC0LG_0RF1RA_1LA0RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F E [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1126_04 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LD0LC_1RE---_1LA1LE_0LE0LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1126_05 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD1RC_1LE0RB_1LB0LD_0LG1RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1126_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_0LB1RE_1RF0RG_0LE0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_0RB1LE_1LF0LG_0RE0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1126_07 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LG1RD_1RC1RE_1LA0RC_---1LE_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RG1LD_1LC1LE_1RA0LC_---1RE_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1126_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RB_1RE1LC_1LF---_1LA0LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1126_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LG1LE_1RD0LF_1LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1126_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE1LA_0LF1LE_1LA0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1126_11 : ~halts (TM_from_str "1RB1LG_0LC0LA_0LD1LC_1RE0LC_1RF0RF_1RB0RE_---0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1126_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD0LF_1LE1RD_1LA1LC_0LE1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1126_13 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_1RB1LE_1LF1LC_---0LG_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1126_14 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD---_1LE0RF_0LE1LA_0RD1RB_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD---_1RE0LF_0RE1RA_0LD1LB_0RB1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1126_15 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_1RE0RD_1LF0RE_0LG0RA_1LG0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1126_16 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RD1LC_0LE0RD_1LF1LB_1RE0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1126_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0LF_0RB1LE_1LF1LC_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1126_18 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1126_19 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD---_1LE0RA_1LF1RE_0LG0LF_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_0LD---_1RE0LA_1RF1LE_0RG0RF_0LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1126_20 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD---_0RE0RC_1LA0LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_0LD---_0LE0LC_1RA0RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1126_21 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_0LF0RA_1RF0RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_0RF0LA_1LF0LG_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1126_22 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_0LF1LE_1RF0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_0RF1RE_1LF0LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1126_23 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD0RF_1RE0LG_---1LA_1RC1RF_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD0LF_1LE0RG_---1RA_1LC1LF_0RD1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1126_24 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_1RE0LE_0RG0RF_1RA1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_1LE0RE_0LG0LF_1LA1LE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
