(* BEC7_1261.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1261) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1261_00 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_0RE1LE_1LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_0LE1RE_1RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1261_01 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RC_1RE1LA_0LE1LA_1LE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD1LC_1LE1RA_0RE1RA_1RE0LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1261_02 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE0RA_1RB0LE_1LG0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE0LA_1LB0RE_1RG0LD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1261_03 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LC1LA_0RE0RG_0LA1RE_1LC0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_0RC1RA_0LE0LG_0RA1LE_1RC0LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1261_04 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1LC---_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1RC---_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1261_05 : ~halts (TM_from_str "1RB1RF_1LC---_1LD0RD_1LE1LD_1RA0LG_1LE0RF_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1261_06 : ~halts (TM_from_str "1RB1RF_1LC---_1RD0RD_1LE1LD_1RA0LG_1LE0RF_0LB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1261_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LC1LA_1LE1RD_0RC0LC_1LC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_0RC1RA_1RE1LD_0LC0RC_1RC0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1261_08 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RD0LC_0LB1RE_0RA---_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0LD0RC_0RB1LE_0LA---_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1261_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_0RG0RF_1RA0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_0LG0LF_1LA0LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1261_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_1LE0LD_0RA0RG_0RA0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_1RE0RD_0LA0LG_0LA0LE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1261_11 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD0RB_0RG0LE_0LD1LF_0RC---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD0LB_0LG0RE_0RD1RF_0LC---_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1261_12 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LC_1RA0RE_1LC1RE_0RG---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RC_1LA0LE_1RC1LE_0LG---_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1261_13 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1RA0RE_1LF1RE_1LD0LF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD1LC_1LA0LE_1RF1LE_1RD0RF_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1261_14 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_0RE0LD_0LF1RF_0RG0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_0LE0RD_0RF1LF_0LG0RE_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1261_15 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD---_1LE1LA_1LF0LC_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1261_16 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RC_1LE0LE_0LF1LE_1LA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1261_17 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD0RB_0LE1LF_1LE0LF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C G [1;1] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1261_18 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RF1LE_---1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LF1RE_---1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1261_19 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_1LE1RF_0LF0LE_0RG1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LA_1RE1LF_0RF0RE_0LG1LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=00 d1=1 *)
Lemma bec7_1261_20 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_0LE0LA_1RF0LE_0RF1LC_1LF1RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1261_21 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE0LB_0LF0RA_0RC0RF_1RE---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1261_22 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1261_23 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_1LE0LD_0RE0RF_1LA0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_1RE0RD_0LE0LF_1RA0RB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1261_24 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RC_0LD0LE_0RA1LF_1LE0LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LC_0RD0RE_0LA1RF_1RE0RE_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
