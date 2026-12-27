(* BEC7_1092.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1092) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1092_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0LE_1LF1LG_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1092_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LF0LG_1RB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1092_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1RB0LF_1LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1092_03 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LF0LE_0RA0LB_1RG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1092_04 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RA_1LB1RD_1RF0RG_1RC0RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LA_1RB1LD_1LF0LG_1LC0LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1092_05 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RA_1LB1RD_1RF1RG_---0RG_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LA_1RB1LD_1LF1LG_---0LG_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1092_06 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RD_1LE0RF_1LA1LF_0LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1092_07 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RB_0LD1RE_1LF0RB_0LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LB_0RD1LE_1RF0LB_0RE1RG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1092_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_0LC1LB_0RF1RE_0RG0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_0RC1RB_0LF1LE_0LG0LD_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1092_09 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RD0LC_1LE1RD_1LF0RB_1LC1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LD0RC_1RE1LD_1RF0LB_1RC1RG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1092_10 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RD0LC_1LE1RF_1LB0RB_1RE1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LD0RC_1RE1LF_1RB0LB_1LE1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1092_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LE1RD_0LA1RF_0LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1092_12 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_1LE0LA_0LF0LF_1LA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1092_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LF0RB_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1092_14 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1RA_1LF0LF_---1RB_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1092_15 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD1RF_1LB0LE_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1092_16 : ~halts (TM_from_str "1RB1LF_0LC---_1RD0RD_1RE1LD_0LA0RE_0LG1LC_0LC0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1092_17 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RD0RD_1RE1LD_0LA0RE_0LB1RD_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1092_18 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LF1LD_0RB1LB_1RA0RB_1LA0RG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F E A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1092_19 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LA0LG_0RF0RA_0RE1RC_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1092_20 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE1RA_1RC1LE_1LA1LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1092_21 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE1RG_1RC1LE_1LA---_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1092_22 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF0LG_0LA1LG_0LF1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1092_23 : ~halts (TM_from_str "1RB1LF_1LC1LG_1RD1LC_1RE0RD_0LF1LB_0LA1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1092_24 : ~halts (TM_from_str "1RB1LF_1LC1RC_0RE1LD_1LC0LD_---0RA_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LC_0LE1RD_1RC0RD_---0LA_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F D C [0] [1] [0;1] [1;1] 5000%N. Qed.
