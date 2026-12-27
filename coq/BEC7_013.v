(* BEC7_013.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 13) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_013_00 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LD0RG_---1LE_1LA1RE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_013_01 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RG_---1RE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_013_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RF_1LA0LE_0LD---_1RB0RG_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_013_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1LD0LF_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_013_04 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB0RG_1RF1LE_1RB0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_013_05 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RE1LD_0LB0RG_1RF1LE_1RB0RF_0RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_013_06 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1RC0LF_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_013_07 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0RC_1LA1RC_1LF0LG_1RA---_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_013_08 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_013_09 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RC_0RE0RA_1LF1RE_0LG0LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LC_0LE0LA_1RF1LE_0RG0RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_013_10 : ~halts (TM_from_str "1RB1LF_1LB0LC_1LD---_1RE1LD_1RF0RE_1LG0RF_0LB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_013_11 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LD0LB_1RE1LG_1RF0RF_0LA0RE_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_013_12 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LF1LD_1RE1LD_1RC0RE_0LA1RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_013_13 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD1LC_1LE0RD_0LB0LA_1RG0LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_013_14 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1LF_0LG1LA_0LA1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_013_15 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RB_0RA0LE_0LD1LC_0LG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0LB_0LA0RE_0RD1RC_0RG---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_013_16 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RA_1LE---_0LF0LC_1LG0LB_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=10 d1=11 *)
Lemma bec7_013_17 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_1LE0LG_0RA1LF_1RB---_1LA0LA") c0.
Proof. solve_bec7_vm 1000%N 2%nat G C C [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_013_18 : ~halts (TM_from_str "1RB1LG_1LC0LG_1RD1LC_0RE0RD_0LF1LB_1RE1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_013_19 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA0LD_1RE---_1LF0LE_1RG1LE_0LC0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_013_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RC_1LE1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_013_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_0LF1LC_1RB1LE_0RG1RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_013_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RD_0LF1LE_0LG1RC_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_013_23 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD---_0RE0RC_1LA0LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD---_0LE0LC_1RA0RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_013_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LC0LD_1LE1LB_1LF0LC_1LA1LG_1LE---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C B (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.
