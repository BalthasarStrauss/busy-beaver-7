(* BEC7_274.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 274) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_274_00 : ~halts (TM_from_str "1RB0RA_1RC1LE_0RD0RA_1RE---_1LF0RF_1LB0LG_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_274_01 : ~halts (TM_from_str "1RB0RB_0LC0RC_1RE1LD_1RB0LD_1RA1RF_1LE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LC_1LE1RD_1LB0RD_1LA1LF_1RE0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_274_02 : ~halts (TM_from_str "1RB0RB_0LC1LF_1RD1LC_0RD1RE_1LA1LG_1LB---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_274_03 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA0LE_1LG0RF_1LG---_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_274_04 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RC_0LD0LE_0LF1LE_1RG1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LC_0RD0RE_0RF1RE_1LG1LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_274_05 : ~halts (TM_from_str "1RB0RC_0LC0RB_1RD1RC_1LE0RD_0LE0LF_1RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LB_1LD1LC_1RE0LD_0RE0RF_1LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_274_06 : ~halts (TM_from_str "1RB0RC_0LC1LE_1LD1RC_1LA0LD_0RG1RF_0LA1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1RD1LC_1RA0RD_0LG1LF_0RA1LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_274_07 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1RG_---1RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1LG_---1LG_0RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_274_08 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RB0LD_1LA1LD_1LC0RF_0RG0RE_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_274_09 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LF0LB_1RC1LE_1LD---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_274_10 : ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_1RA0LA_1LF1RD_1LG1RF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LE1RD_1LA0RA_1RF1LD_1RG1LF_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_274_11 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LF1LD_1RE0RF_---0RD_1RG0LF_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RF1RD_1LE0LF_---0LD_1LG0RF_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_274_12 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RE0LD_1RE0LF_1RA0RG_1LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LD_1LE0RD_1LE0RF_1LA0LG_1RD0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_274_13 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_0RE0LD_1LF1LG_1RG1LF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_0LE0RD_1RF1RG_1LG1RF_0RA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_274_14 : ~halts (TM_from_str "1RB0RC_1RC0RB_1LC0LD_1LE1RE_1RA1LF_---1LG_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_274_15 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_0LF0LE_0RA1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_0RF0RE_0LA1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_274_16 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_1LF0LE_0RB1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_1RF0RE_0LB1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_274_17 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LG1RA_0RE---_1LF0RE_0LF0LG_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_0RG1LA_0LE---_1RF0LE_0RF0RG_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_274_18 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RA_0LE1RC_1RG1LF_1LG0LE_1LE0RA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [1;0;1] [1;0;0] [1;1;1] [1;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_274_19 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD---_1LF1RE_0RD1RD_0LG1LF_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD---_1RF1LE_0LD1LD_0RG1RF_1LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_274_20 : ~halts (TM_from_str "1RB0RD_1RC0RB_0LC1LD_0LE0RA_1LF0LG_1RB1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_274_21 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LB_1LF0RF_1LG0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_274_22 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LG_0LF0LF_1RA1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_274_23 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LG_1LF0RF_1LB0LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_274_24 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RG_1RD1LA_1LF1RE_1LA0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LG_1LD1RA_1RF1LE_1RA0RF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
