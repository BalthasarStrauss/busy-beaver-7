(* BEC7_092.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 92) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_092_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_0RF1RG_1LD1RF_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1RF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_092_01 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_1LE1RF_1RG0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_1RE1LF_1LG0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_092_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RG_1LD1RF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_092_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1LF0RF_0RG1RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1RF0LF_0LG1LF_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_092_04 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1RG_0RF1RE_1RA0RG_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1LG_0LF1LE_1LA0LG_1LF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_092_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1LE0RC_0RF0RG_1RA1RE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1RE0LC_0LF0LG_1LA1LE_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_092_06 : ~halts (TM_from_str "1RB---_1LC1RE_1RE0LD_0RA1LB_0RF0RC_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LE0RD_0LA1RB_0LF0LC_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G D [0;1] [1;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_092_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC1RD_0RB0LF_0LE1LC_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC1LD_0LB0RF_0RE1RC_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_092_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RA0LD_1RE0RA_1LF1RG_0LC0LF_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LA0RD_1LE0LA_1RF1LG_0RC0RF_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_092_09 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RA_1LE0RC_1LF0LG_1RD0LE_0RD0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_092_10 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RB_1LE0RD_0LE0LF_1RC0LG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LB_1RE0LD_0RE0RF_1LC0RG_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_092_11 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_1LF0LE_0RC0LE_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_1RF0RE_0LC0RE_0LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_092_12 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RB_0RF0LE_0LD0RA_1LC1RG_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LB_0LF0RE_0RD0LA_1RC1LG_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_092_13 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RB_1LE0RC_0LE1LF_0LA1RD_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LB_1RE0LC_0RE1RF_0RA1LD_1RE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_092_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_0LB0LE_0LF1LC_1LA0LE_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_0RB0RE_0RF1RC_1RA0RE_0RA0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_092_15 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LG0LB_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_092_16 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LG0LB_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_092_17 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0LF_1LC1LD_0LG0RB_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_092_18 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0LG_1LB1LF_0LE0LD_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_092_19 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RC_1RE0LE_1LA1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_092_20 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RF_0RA1RE_0LF0LE_0RG1LE_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LF_0LA1LE_0RF0RE_0LG1RE_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_092_21 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1RF_0RA1LE_0LD0LE_0RG0LC_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD1LF_0LA1RE_0RD0RE_0LG0RC_0RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_092_22 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RF0LE_0LD1LC_1RC1RG_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LF0RE_0RD1RC_1LC1LG_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_092_23 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0RE0LD_0LC1RF_0RB0RA_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0LE0RD_0RC1LF_0LB0LA_0RF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_092_24 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD0RC_1LA1RD_---1RF_1RG0RF_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD0LC_1RA1LD_---1LF_1LG0LF_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
