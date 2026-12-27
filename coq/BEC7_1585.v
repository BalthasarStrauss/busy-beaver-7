(* BEC7_1585.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1585) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1585_00 : ~halts (TM_from_str "1RB0RE_0LC0RE_0LF1LD_1RB1LG_1LC0RA_1RD1LB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1585_01 : ~halts (TM_from_str "1RB0RE_0RC0RB_1RD1RG_1LE1RD_0LF0LE_0RA1LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LB_1LD1LG_1RE1LD_0RF0RE_0LA1RE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1585_02 : ~halts (TM_from_str "1RB0RE_0RC0RG_0RD1RC_1LE1RA_1LF1LA_1RC0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_0LD1LC_1RE1LA_1RF1RA_1LC0RF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1585_03 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0RC_0LD1LA_1RF0LC_0RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0LC_0RD1RA_1LF0RC_0LD1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1585_04 : ~halts (TM_from_str "1RB0RE_1LC---_0RD1RC_1LE1RA_1LF1RD_0RD0LG_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LD1LC_1RE1LA_1RF1LD_0LD0RG_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_1585_05 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE0LD_1LC1LB_1RA1RF_1LG1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE0RD_1RC1RB_1LA1LF_1RG1LG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [1;0;1] [1;1;1] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1585_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LE0RF_1LB0RB_---1RG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RE0LF_1RB0LB_---1LG_0RB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1585_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LE1RD_0RF1RG_---1LB_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RE1LD_0LF1LG_---1RB_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1585_08 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_0RG0RF_0LF1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_0LG0LF_0RF1LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1585_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1RG_1RA1RF_0RA---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1LG_1LA1LF_0LA---_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1585_10 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA1LB_---0RA_0RF1RA_1LG0RE_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_1RA1RB_---0LA_0LF1LA_1RG0LE_0RG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1585_11 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_1LA1RG_1LF1RE_0LA0LF_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_1RA1LG_1RF1LE_0RA0RF_1RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1585_12 : ~halts (TM_from_str "1RB0RE_1RC1LD_0RD0RD_1LA1RD_1LF1RE_1LG0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RD_0LD0LD_1RA1LD_1RF1LE_1RG0RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1585_13 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD---_1LA0RG_1LF1RE_0LG0LF_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD---_1RA0LG_1RF1LE_0RG0RF_0RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1585_14 : ~halts (TM_from_str "1RB0RF_0LC1LC_0LD0LB_1LE0LG_1RF1LE_1RA0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1585_15 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD---_0LE0LD_1RA1LE_0RG1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_0RD---_0RE0RD_1LA1RE_0LG1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1585_16 : ~halts (TM_from_str "1RB0RF_0RC1LC_1LD0LG_1LE1LB_1RA0LD_0RA1RE_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1585_17 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE---_1RB0LE_1RG0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE---_1LB0RE_1LG0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1585_18 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RB_1RB0LE_1RG0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LB_1LB0RE_1LG0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1585_19 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0LF_1LE1RA_1RB0LE_0RG0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0RF_1RE1LA_1LB0RE_0LG0LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1585_20 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_0LD1RE_1RC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_0RD1LE_1LC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1585_21 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RE_1LC---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LE_1RC---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1585_22 : ~halts (TM_from_str "1RB0RF_0RC1RF_0RD---_0LD0LE_1RA1LE_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_0LD---_0RD0RE_1LA1RE_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1585_23 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LC_1LE0LE_1RA0LC_0RG1RG_0RA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;0;1] [0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1585_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE1LD_1LC0LD_1RG1RA_1RE0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE1RD_1RC0RD_1LG1LA_1LE0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.
