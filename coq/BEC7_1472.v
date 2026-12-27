(* BEC7_1472.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1472) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1472_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE1LD_1LA1LF_1LA1LC_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1472_01 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1RC0LF_0LG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1472_02 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LG_1LA0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1472_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LB_1LG0LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1472_04 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF0LF_1LA0LG_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1472_05 : ~halts (TM_from_str "1RB0LE_1RC1LC_0RD0LF_1LE0LG_0LA1LD_0RC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RC_0LD0RF_1RE0RG_0RA1RD_0LC0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1472_06 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD0RC_1LA1RG_---1RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD0LC_1RA1LG_---1LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1472_07 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RB_1RF0LE_0LA1LC_---1RG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LB_1LF0RE_0RA1RC_---1LG_0RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1472_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RF_1LA0RC_0LA1LD_1RD---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LF_1RA0LC_0RA1RD_1LD---_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1472_09 : ~halts (TM_from_str "1RB0LF_0LC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_0RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1472_10 : ~halts (TM_from_str "1RB0LF_0LC0LF_1LE1LD_1LB1LG_1RF1LE_1RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1472_11 : ~halts (TM_from_str "1RB0LF_0LC0RG_---1LD_1RD1LE_0LA1LF_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1472_12 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0LD_1LB1LF_0RB---_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1472_13 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_1RB1LG_1LF0RE_0RA0LD_---0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1472_14 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1RF_1LE---_0LA0LD_0LG1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1472_15 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RE_1RC1RB_0RD---_0LG1LA_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1LE_1LC1LB_0LD---_0RG1RA_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1472_16 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_1RE1LG_1RC1RE_0LA1LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_1LE1RG_1LC1LE_0RA1RF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1472_17 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LC_0LB0RD_0LE1LA_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1472_18 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LE1LD_1LA0RD_0LF0LG_1RD1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1472_19 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RC1RD_0LG1RE_1LF0RD_---0LD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1472_20 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RD0LC_1RE0RA_1LA1RD_1RB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_0LD0RC_1LE0LA_1RA1LD_1LB1RG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1472_21 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_0LA1LE_1RG0LA_0LB0RF_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1472_22 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=10 d1=11 *)
Lemma bec7_1472_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1RG_1LF1RE_1RD0RD_0LA1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD1LG_1RF1LE_1LD0LD_0RA1RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=10 d1=11 *)
Lemma bec7_1472_24 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1RG_1LF1RE_1RD0RD_0LA1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD1LG_1RF1LE_1LD0LD_0RA1RA_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.
