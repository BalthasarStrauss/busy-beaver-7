(* BEC7_825.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 825) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_825_00 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RD0RA_1LE0LC_0LD1LF_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LE_1LD0LA_1RE0RC_0RD1RF_1RB0RG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F G [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_825_01 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LG_0LC0RA_1RB1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RB0RG_0RC0LA_1LB1RG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_825_02 : ~halts (TM_from_str "1RB1RD_1LC---_1LF1LD_1RE0RD_1RC0RA_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1RF1RD_1LE0LD_1LC0LA_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_825_03 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LD_1RE0LB_---0RF_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RD_1LE0RB_---0LF_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B D [0;1] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_825_04 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LD_1RE0LB_---1LF_1LB1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RD_1LE0RB_---1RF_1RB1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_825_05 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LD0LC_1RE0LB_1RF0RA_0RG0LE_0LC---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_825_06 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RB0LD_0RE0LC_1RA1RF_---0RB_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_1LB0RD_0LE0RC_1LA1LF_---0LB_1LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_825_07 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RD_1LE0RA_1LF1RE_1LG0LF_0RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0LD_1RE0LA_1RF1LE_1RG0RF_0LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_825_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LB0RF_0LG1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_825_09 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1RB0RF_0LG1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_825_10 : ~halts (TM_from_str "1RB1RD_1RC1RF_1RD---_1LE0RD_0LE1LA_0RG0RE_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1LD---_1RE0LD_0RE1RA_0LG0LE_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_825_11 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD0RF_1LE0RD_0LE0LA_1LA1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1LD0LF_1RE0LD_0RE0RA_1RA1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_825_12 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1LC_1RA0RA_1RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD1RC_1LA0LA_1LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_825_13 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RG_1RC---_1LF0RE_0LF0LA_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LG_1LC---_1RF0LE_0RF0RA_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_825_14 : ~halts (TM_from_str "1RB1RE_1LB0LC_1LD0RC_0RA0LD_1RF---_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB0RC_1RD0LC_0LA0RD_1LF---_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_825_15 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD0LC_1RA1LF_0RB0RG_1RG1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD0RC_1LA1RF_0LB0LG_1LG1RD_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_825_16 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RE0RG_0LD1RF_0RA---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LE0LG_0RD1LF_0LA---_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_825_17 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_1LE0LD_0RA0RG_1RD---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_1RE0RD_0LA0LG_1LD---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_825_18 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RC_1LE0LD_0RA1RC_1RG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LC_1RE0RD_0LA1LC_1LG0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_825_19 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RG_1LF0LA_0LF---_0LE0LB_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LG_1RF0RA_0RF---_0RE0RB_0LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_825_20 : ~halts (TM_from_str "1RB1RE_1RC0RB_0LC1LD_0LF0RE_1RB1LE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_825_21 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LE1RD_1RC---_1LF0LF_1RG0LE_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_1RE1LD_1LC---_1RF0RF_1LG0RE_0LA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_825_22 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RG1LD_1RB0LD_1RF0LC_1RA1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LG1RD_1LB0RD_1LF0RC_1LA1LC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_825_23 : ~halts (TM_from_str "1RB1RF_0LC1RD_0LC1LA_0RE1RG_1LC1RE_1LC0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LD_0RC1RA_0LE1LG_1RC1LE_1RC0LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_825_24 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD0RA_1LE1RC_1LF0LE_0RC0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RG_1LD0LA_1RE1LC_1RF0RE_0LC0LB_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.
