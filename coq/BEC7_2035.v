(* BEC7_2035.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2035) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2035_00 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RE0LD_1LA1RG_1RA0RF_0RC0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_1LE0RD_1RA1LG_1LA0LF_0LC0LD_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2035_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_1RB1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_1LB1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2035_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LA1LA_0RF1RE_1RF0RG_0RC1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RA1RA_0LF1LE_1LF0LG_0LC1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2035_03 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RD0LC_1RE0RF_1LE0RB_1RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1LD0RC_1LE0LF_1RE0LB_1LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_2035_04 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1RC_1LE1RE_1LA0RF_0RE0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1LC_1RE1LE_1RA0LF_0LE0LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2035_05 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LG1LD_1LE---_0RF0RE_1LA1RF_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2035_06 : ~halts (TM_from_str "1RB0LB_0LC1LE_1LD1LC_1RE0RG_0LA0RF_0RE1RD_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2035_07 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RB_0LE0RD_0LA1LA_---1LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2035_08 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RC1RD_1LE0RF_1LF0RE_0LF0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LC1LD_1RE0LF_1RF0LE_0RF0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2035_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LD1LC_1RE---_1RF0LE_0RF0RG_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2035_10 : ~halts (TM_from_str "1RB0LB_1LC1RB_1LD0LC_1RE0RG_1RA0RF_1RD---_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LB_1RD0RC_1LE0LG_1LA0LF_1LD---_0LF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2035_11 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD0LC_1LB0RE_1RF1LE_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD0RC_1RB0LE_1LF1RE_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2035_12 : ~halts (TM_from_str "1RB0LC_0LC0RF_---1LD_1LE0LD_0RE1LA_1RG1RF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LF_---1RD_1RE0RD_0LE1RA_1LG1LF_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2035_13 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1LE1LF_1LB1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2035_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_1RE0LC_1RB1RF_1RB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RB_1LE0RC_1LB1LF_1LB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2035_15 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RE0RD_0RE1RB_1LF1RC_0LG0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LE0LD_0LE1LB_1RF1LC_0RG0RF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_2035_16 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RE1LD_1LC0LA_---1RF_0RF0RA_0LF0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_2035_17 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD---_1LA0RE_1RF0RD_1LF1LG_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD---_1RA0LE_1LF0LD_1RF1RG_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_2035_18 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0RC_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2035_19 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_1LF1LF_1LC0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2035_20 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0LD_1LA1LG_0RB1RA_1RA---_1LA0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2035_21 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD1LC_0LA1LE_1LA0RF_1RE1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1LD1RC_0RA1RE_1RA0LF_1LE1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2035_22 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RG_0RE0LA_1LC0RF_1RD1RD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LG_0LE0RA_1RC0LF_1LD1LD_0RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2035_23 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA0RF_1LG1LE_0LA1LE_0RB0RC_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2035_24 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LA1LC_0LA0LF_1RG---_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RA1RC_0RA0RF_1LG---_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
