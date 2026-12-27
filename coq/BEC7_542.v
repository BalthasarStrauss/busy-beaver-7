(* BEC7_542.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 542) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_542_00 : ~halts (TM_from_str "1RB0RD_0RC0RB_0LD1RC_1RC1LE_1LG0LF_1RA---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=10 *)
Lemma bec7_542_01 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LC1RA_0LE0LC_1LF---_0LG1LE_0RA1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B B [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_542_02 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD1RG_1LE1RD_1LA0LE_0LA1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD1LG_1RE1LD_1RA0RE_0RA1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_542_03 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_1LB0LE_0LB1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_1RB0RE_0RB1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_542_04 : ~halts (TM_from_str "1RB0RD_0RC1RF_0LD---_1LE1RD_1LA0LE_0RG1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_0RD---_1RE1LD_1RA0RE_0LG1RG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_542_05 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RC1LB_0LE0RA_1LE0LF_1LG0LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_542_06 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LG_1LF0RF_1LB0LD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_542_07 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LF_0LD---_1LG0LF_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_542_08 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LF_0LD---_1LG0LF_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_542_09 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1RF_0RG1LE_0LF0LE_0RA1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1LF_0LG1RE_0RF0RE_0LA1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_542_10 : ~halts (TM_from_str "1RB0RD_1RC1RD_0LA---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_0RA---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_542_11 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA0LC_1LC1RD_0RF---_1LG1RF_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA0RC_1RC1LD_0LF---_1RG1LF_0LD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_542_12 : ~halts (TM_from_str "1RB0RD_1RC1RF_0RD0LC_1LE1RA_0LB0RG_1LC1LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_0LD0RC_1RE1LA_0RB0LG_1RC1RE_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_542_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LA_1LE1RD_1LA0LE_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0RA_1RE1LD_1RA0RE_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_542_14 : ~halts (TM_from_str "1RB0RE_0LC1RF_0LD1LC_1RE0LC_1RA0RA_0RC1LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_542_15 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_1RC---_1LG1RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_1LC---_1RG1LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_542_16 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RA0LD_1RE0LG_1LB1RF_1RE0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_0LA0RD_1LE0RG_1RB1LF_1LE0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_542_17 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RF0LD_1RA0LC_0RF1RD_1LA1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1LF0RD_1LA0RC_0LF1LD_1RA1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_542_18 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LC_1RE0LF_1RB1LA_1LG0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_542_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LC_1RA0RF_0RG0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RC_1LA0LF_0LG0RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_542_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LF_0LF1RG_1RD1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RF_0RF1LG_1LD1RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_542_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1RF_1RD1RG_1LC0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1LF_1LD1LG_1RC0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_542_22 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD1RC_0RB0LD_1RF0RF_1RA1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD1LC_0LB0RD_1LF0LF_1LA1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_542_23 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_1LA1RD_1LF1RE_0LG0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_1RA1LD_1RF1LE_0RG0RF_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_542_24 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB0RD_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1RB0LD_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
