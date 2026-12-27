(* BEC7_456.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 456) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_456_00 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0LE_0LF0LE_1LG1LD_0LG---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_456_01 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RE0LD_0LC0LE_1LB1RF_1RB1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LE0RD_0RC0RE_1RB1LF_1LB1LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_456_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_0RD1LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_0LD1RG_1RB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_456_03 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LG0LD_1LE0LF_0LF---_1LB0LD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RG0RD_1RE0RF_0RF---_1RB0RD_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=00 d1=1 *)
Lemma bec7_456_04 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RC_0LD0RE_1RB1LF_1LG---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LC_0RD0LE_1LB1RF_1RG---_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_456_05 : ~halts (TM_from_str "1RB0RB_1RC0RD_0LD0RC_1LF1LE_1LG1LC_1RA---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_456_06 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0RE_0LE1LD_1RA1LF_0LG1LC_---0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_456_07 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RD0LC_0RE1RD_1LF1RG_1LC1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LA_1LD0RC_0LE1LD_1RF1LG_1RC1RA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_456_08 : ~halts (TM_from_str "1RB0RC_1LC---_0LD1RA_1RE0RA_1LF1RD_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0RD1LA_1LE0LA_1RF1LD_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_456_09 : ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_1RA0LA_1LF1RD_1LG0RF_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LE1RD_1LA0RA_1RF1LD_1RG0LF_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_456_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LD0LC_0RE1LB_1RF1RD_1RG---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1RD0RC_0LE1RB_1LF1LD_1LG---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_456_11 : ~halts (TM_from_str "1RB0RC_1RC0RD_0LD0RA_0LF1LE_1LF1LC_1LB0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_456_12 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_456_13 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_1RF0LE_0LF1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_1LF0RE_0RF1LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_456_14 : ~halts (TM_from_str "1RB0RD_1LC1RC_---1RD_0RG0LE_0LA1LF_1LG1LD_1RB1LG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E G (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_456_15 : ~halts (TM_from_str "1RB0RD_1RC0RE_1RD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1LD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_456_16 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LB_0LE1LF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_456_17 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RA1LE_1RC0LE_1RG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LA1RE_1LC0RE_1LG1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_456_18 : ~halts (TM_from_str "1RB0RE_0LC1LD_0RF1LD_1LE1LG_0LB0RA_1LG---_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_456_19 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1LC_0RD0LE_1LF---_0RG0LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD1RC_0LD0RE_1RF---_0LG0RF_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_456_20 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD---_1LA0LD_1LD1RE_0RG1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD---_1RA0RD_1RD1LE_0LG1RG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_456_21 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD---_1LA0LD_1LD1RE_0RG1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD---_1RA0RD_1RD1LE_0LG1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_456_22 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LD1LB_1RA0LC_0RG0RF_---1RD_0LA0RE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_456_23 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD1LC_1RA0LF_1LC0RB_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_456_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_1LD1RF_0RG0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_1RD1LF_0LG0LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
