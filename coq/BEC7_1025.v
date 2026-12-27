(* BEC7_1025.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1025) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1025_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1RG1LE_1LF0LE_1LD---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1025_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LC_1LF1LE_1LD0LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1025_02 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_0LE1LD_1RF1RG_1RA---_0LD0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1025_03 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LE0LD_1LB0LD_1RB0RF_0LG0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RE0RD_1RB0RD_1LB0LF_0RG0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1025_04 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RD1LC_1LF1LE_0LG0LD_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1025_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE0LD_1LB---_1RA1LE_0LG1LA_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1025_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_1LE0LF_1RC1LB_0LE1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1025_07 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD0LG_1LF1LE_---0LC_0RB0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1025_08 : ~halts (TM_from_str "1RB0RA_1RC0RB_0LD1LC_1RA1LE_1LF1RC_0LG---_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1025_09 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD0LE_1LE1LB_0RF0LE_1LD0LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD0RE_1RE1RB_0LF0RE_1RD0RB_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1025_10 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD1RA_0LE0RD_0LB---_1RG0LD_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1025_11 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LC1LD_1RF0LE_0LB0RF_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1025_12 : ~halts (TM_from_str "1RB0RB_1LA1RC_1LD0RC_0LE1LD_0RB0LF_0LG1LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1025_13 : ~halts (TM_from_str "1RB0RB_1LC0LB_1LD1LA_1RE1LG_1RF1LE_0LD0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1025_14 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_0LE1LF_0LC0LG_1LG---_1LE0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1025_15 : ~halts (TM_from_str "1RB0RB_1LC0RG_---1RD_1LE1RD_0RF0LE_1LD1LA_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_---1LD_1RE1LD_0LF0RE_1RD1RA_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1025_16 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RF_0RD0RA_1LB1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LF_0LD0LA_1RB1LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1025_17 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_1RG0RA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_1LG0LA_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1025_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_0RG1RF_1RD0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_0LG1LF_1LD0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1025_19 : ~halts (TM_from_str "1RB0RC_0RC0RB_0LD0RF_1LE0LG_0LF1LE_1RA1LC_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E B C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1025_20 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RC1LD_1LE1RG_0LB0RF_0RC---_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_1LC1RD_1RE1LG_0RB0LF_0LC---_0LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1025_21 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1RB1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1LB1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1025_22 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1RC1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1LC1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1025_23 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_0RE0LD_1LF1LG_1LG1LF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_0LE0RD_1RF1RG_1RG1RF_0RA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1025_24 : ~halts (TM_from_str "1RB0RD_0LC0LB_0LG1RD_0RE1RC_0RF---_1LB1RF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_0RG1LD_0LE1LC_0LF---_1RB1LF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
