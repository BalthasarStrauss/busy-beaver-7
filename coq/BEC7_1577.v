(* BEC7_1577.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1577) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1577_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0RG_0RE1RB_1LF1RD_0LG1LF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1LD0LG_0LE1LB_1RF1LD_0RG1RF_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_1577_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RE1LD_1LB0RG_0RF0RF_1RD1RG_1RA1RE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C E (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [0;1;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1577_02 : ~halts (TM_from_str "1RB---_0LC0LD_1RE1LD_0LB0RF_0LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1577_03 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1LD_0LE1LF_0LF0LE_1RG0RA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=0011 *)
Lemma bec7_1577_04 : ~halts (TM_from_str "1RB---_0LC1RE_1LA1LD_0LB1LF_1RB0RE_1LG0LF_1LC1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F E B [0] [1] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1577_05 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RB_1LE---_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LB_1RE---_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1577_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_0LE0LD_0RG0LF_1LE1RE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_0RE0RD_0LG0RF_1RE1LE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1577_07 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1LD_1RE0LB_1LF0RD_1LC0LG_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1LD1RD_1LE0RB_1RF0LD_1RC0RG_0RF0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G F [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1577_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RD_1LE0RF_1LB0LE_1LG1RG_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LD_1RE0LF_1RB0RE_1RG1LG_1RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_1577_09 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LF_0LE0LD_0RA0LC_0RG0RA_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RF_0RE0RD_0LA0RC_0LG0LA_0LD1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1577_10 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0RF_1RE0LD_1LC1LG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0LF_1LE0RD_1RC1RG_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1577_11 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LC_0LA1RE_1RF1RE_1LB0RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_0LD0RC_0RA1LE_1LF1LE_1RB0LG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1577_12 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LC0LG_1RF0LE_0RF1RD_1LC0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1577_13 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_1RE0LD_0RE0RF_1LB1RF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1577_14 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_1LE0LD_0RF0LD_0RG1RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_1RE0RD_0LF0RD_0LG1LF_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1577_15 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_0RE1RD_1LB1RF_1RA1RG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_0LE1LD_1RB1LF_1LA1LG_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1577_16 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1RC1LB_0RG1RF_0LF1RB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1LC1RB_0LG1LF_0RF1LB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1577_17 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LC_0RE0LD_1LG1RF_0RB1RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LD0RC_0LE0RD_1RG1LF_0LB1LF_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1577_18 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0LF_1LF0RB_1RF0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0RF_1RF0LB_1LF0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1577_19 : ~halts (TM_from_str "1RB---_1LC1RA_0RD0LC_1LE0RF_0LB0RB_1RG1RE_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LD0RC_1RE0LF_0RB0LB_1LG1LE_1RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1577_20 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RB_0RA1RF_0RG1LD_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LB_0LA1LF_0LG1RD_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1577_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1RG_1RA0RF_1RD0RE_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1LG_1LA0LF_1LD0LE_1RF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1577_22 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC1RD_0RB0LF_0LE1LC_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC1LD_0LB0RF_0RE1RC_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1577_23 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1RC_1LE0RC_1RB0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=01 d1=1 *)
Lemma bec7_1577_24 : ~halts (TM_from_str "1RB---_1RC0LE_0LC1LD_0LF1LE_0LB0RF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G A [0;1] [0;0] [1] [0] 5000%N. Qed.
