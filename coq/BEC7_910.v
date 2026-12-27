(* BEC7_910.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 910) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_910_00 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_1LG1LF_1LC0RC_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_910_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LF_0LA0RD_1LF---_1LC0LG_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_910_02 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1LC_0LA0RD_1LF1RG_1RC0LB_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_910_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_1RE1RB_1LF1RE_1LC0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LB_1LE1LB_1RF1LE_1RC0RF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_910_04 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RD1RC_1LA0RC_0LA1LD_1RG1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RF_1LD1LC_1RA0LC_0RA1RD_1LG1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_910_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1LD_1LB1LB_1LA1LF_1LA---_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_910_06 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RG_1LE1RC_0LA0RF_1LD1LC_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LG_1RE1LC_0RA0LF_1RD1RC_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_910_07 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD---_1LE0RF_1RC1LA_0RG1LF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RB_1LD---_1RE0LF_1LC1RA_0LG1RF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_910_08 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RB_0LE1RF_0LA1LE_1RB1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_910_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD1LC_0RG1LE_0LF1LE_1LA---_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [0;0;1] [0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_910_10 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD1LG_0LE0RB_0LG1LF_---1LD_1LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G B D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_910_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD1RG_1LE1RA_1RB0LF_0RB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD1LG_1RE1LA_1LB0RF_0LB1RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_910_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RA_1LA0RF_0LA1LD_1RD1RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LA_1RA0LF_0RA1RD_1LD1LF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0011 *)
Lemma bec7_910_13 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RG_---1RE_0LA1RF_1LA0RC_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD0LG_---1LE_0RA1LF_1RA0LC_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_910_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RG1LA_0LF0LB_1LG0LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_910_15 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LE_0RA0LF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_910_16 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF1LD_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_910_17 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD1RG_1LA0RC_0LA1RF_0LB---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD1LG_1RA0LC_0RA1LF_0RB---_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_910_18 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LB_0LF1RE_---1LC_1RG0LD_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_910_19 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RF_1RB1LE_1LB1LD_0LD0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_910_20 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RA_1RE---_1LA0RG_0LA1LE_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LA_1LE---_1RA0LG_0RA1RE_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_910_21 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RE1LD_1RE0LA_1RB1LE_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_910_22 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LD0LB_1RE0LG_1RF1LE_1RA0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_910_23 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_1RB1LA_1RB0RE_0LG0LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_910_24 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1LG_0LE0RD_1LA1LE_0LB0LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1] [0] [0;1] [1;1] 5000%N. Qed.
