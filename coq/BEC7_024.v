(* BEC7_024.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 24) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_024_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LB0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_024_01 : ~halts (TM_from_str "1RB0LF_0LC---_0RD0RC_1LE1RD_1LF1LA_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_024_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1RG_1LE0RD_0LE0LA_1RA0RC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA1LG_1RE0LD_0RE0RA_1LA0LC_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_024_03 : ~halts (TM_from_str "1RB0LF_1LB0RC_---1RD_1RE1RG_1LA0RD_0LA1LF_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_---1LD_1LE1LG_1RA0LD_0RA1RF_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_024_04 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RD1LC_1RE1RD_1LA0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0LD1RC_1LE1LD_1RA0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_024_05 : ~halts (TM_from_str "1RB0LG_0LC0RG_0RE1RD_1RC0LD_1LF0LG_1RA---_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_0LE1LD_1LC0RD_1RF0RG_1LA---_0LF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_024_06 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD---_1LA0LE_0RF0RF_0LC0RE_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_024_07 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RE1LD_0LB0RG_1LF---_1LG1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_024_08 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LG1LD_0LE---_1LF0LE_1LC0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_024_09 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LE1LD_0LC0LF_1RA1LC_1RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_024_10 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG1LD_1LE0LF_0LF0LD_1LC---_1RA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_024_11 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LG1LD_0LE0LF_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_024_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LD_1RG1LF_0LD0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_024_13 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1LG---_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_024_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LE0LD_0LC---_0RF1LB_1RG0RF_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RE0RD_0RC---_0LF1RB_1LG0LF_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_024_15 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE0LD_1RE0LG_1LE0LF_1RA1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_024_16 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE1LD_0LB0LB_1LF---_1RA1LF_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_024_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LC_1LF1RG_1RE---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RC_1RF1LG_1LE---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_024_18 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0RF_1LE1LD_1RF0LG_---1RA_0LG0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_024_19 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RC_0RE0LD_0LC1RF_0RB---_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LC_0LE0RD_0RC1LF_0LB---_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_024_20 : ~halts (TM_from_str "1RB0RB_0LC0RA_0RE0LD_1LB1LF_0LF1LE_1RG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_024_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA0LE_0RG1RF_1LE0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA0RE_0LG1LF_1RE0LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_024_22 : ~halts (TM_from_str "1RB0RC_0LC0RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_024_23 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1LF_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1RF_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_024_24 : ~halts (TM_from_str "1RB0RC_1RC0RB_1LD1LA_0RG0LE_0LD0RF_1RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LB_1RD1RA_0LG0RE_0RD0LF_1LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.
