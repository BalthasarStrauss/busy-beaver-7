(* BEC7_1932.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1932) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1932_00 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LD0LC_1RE1LC_0LF0RE_1LA1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=0011 *)
Lemma bec7_1932_01 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LG1LA_1RB0RD_1LF0LE_1LC1RC_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D B [0] [1] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1932_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1RG_1LE---_1LA1LF_0LC0LG_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G C [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1932_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RC_0LA0LD_1RE1RF_1RG1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LC_0RA0RD_1LE1LF_1LG1RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1932_04 : ~halts (TM_from_str "1RB1LE_1LC0LE_0LC1LD_1RA1RF_---1RD_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RE_0RC1RD_1LA1LF_---1LD_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1932_05 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RE0LF_1RB0RA_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1932_06 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_0RA0RE_0RF0LB_1RG1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_0LA0LE_0LF0RB_1LG1LD_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1932_07 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB1RD_0LF1LF_0LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1932_08 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0LA_1LB0RC_---1LF_0LB0LG_0LB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1932_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD1RF_0LE0LE_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1932_10 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_1RE0RD_0LF1LG_0LA0RB_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1932_11 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LF_0LC---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1932_12 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE1LD_0LC0LF_1RB1LE_1LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1932_13 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_0LE1LC_1RA---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1932_14 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA1LE_1LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1932_15 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0RE0RD_0LF0RA_1LG0LF_0LA---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1932_16 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RE_0LE0RD_0LA1LF_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1932_17 : ~halts (TM_from_str "1RB1LF_1LC---_1LB1LD_1RE0LA_0RE0RC_0LG1LF_1RE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1932_18 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF0LG_0LA1LE_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1932_19 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0RG1RF_1LE0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0LG1LF_1RE0LB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1932_20 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RE0LD_1LB0LD_---0RA_0RG0RE_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LE0RD_1RB0RD_---0LA_0LG0LE_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1932_21 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA1LG_1LB0RB_1RC0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1932_22 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RC_0LE0RE_0LA1RB_0LG1LF_1RB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1932_23 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0RE_1LA1RE_0RC1RB_---1LD_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1932_24 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD0RC_0LA0RE_1RD1LE_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
