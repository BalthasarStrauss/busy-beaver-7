(* BEC7_1832.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1832) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1832_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LA1RC_1LE1RD_1LA0LE_0RC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_0RA1LC_1RE1LD_1RA0RE_0LC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1832_01 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA1LC_1LE1RD_0LC0LE_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA1RC_1RE1LD_0RC0RE_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1832_02 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RF1LD_1RA0LE_1LF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1832_03 : ~halts (TM_from_str "1RB0RE_0LC0RF_0LD1LC_1RE0LC_1RA0RA_0LG1LF_---0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1832_04 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LE0LD_1LB---_1RF1LE_0RA0RF_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1832_05 : ~halts (TM_from_str "1RB0RE_0RC---_0LD0RF_1LE1RA_1LF0LC_1RG0LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_0RD0LF_1RE1LA_1RF0RC_1LG0RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1832_06 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RB_1RA0LF_1RC0LD_0LF1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LB_1LA0RF_1LC0RD_0RF1RC_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E F (@nil Sym) (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1832_07 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RC_1RD1LA_1LF1RE_1LA0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1LC_1LD1RA_1RF1LE_1RA0RF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1832_08 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0RC_0LD1LA_1RF0LC_0RD1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0LC_0RD1RA_1LF0RC_0LD1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1832_09 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_1RC---_1LF1RE_1LG0LF_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_1LC---_1RF1LE_1RG0RF_0LG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1832_10 : ~halts (TM_from_str "1RB0RE_1LC---_1RC1RD_1RA1LD_0RF1RE_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1LC1LD_1LA1RD_0LF1LE_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1832_11 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LE0LD_1LB0LB_1RF0LE_0RF0RA_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1832_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_1RF0LD_0RG0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_1LF0RD_0LG0LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1832_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1RD_1RB0RF_1LE1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1LD_1LB0LF_1RE1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1832_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RE0LD_1RA0LC_0RF---_1LG1RG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LE0RD_1LA0RC_0LF---_1RG1LG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_1832_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RF0LD_1LE0LD_1RA1LC_0RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LF0RD_1RE0RD_1LA1RC_0LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D E [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1832_16 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1LB0LG_1LF0RF_1LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_1RB0RG_1RF0LF_1RA1LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1832_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LE0LA_1RA0LF_0RG0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RE0RA_1LA0RF_0LG0RG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1832_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF1RG_1RD0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF1LG_1LD0LE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1832_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0RC_0RG1LF_0LE---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0LC_0LG1RF_0RE---_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1832_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0LC_0LF0RF_0RG1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0RC_0RF0LF_0LG1LD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1832_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_0RE1RG_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_0LE1LG_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1832_22 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RD1LB_---0RE_0LF0RA_1LF0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1832_23 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RA0LD_1LE0LF_1RA0RC_1LD0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0LA0RD_1RE0RF_1LA0LC_1RD0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1832_24 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RD_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LD_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
