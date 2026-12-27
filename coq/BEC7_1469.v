(* BEC7_1469.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1469) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1469_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RC_0LD0LE_0RG0LF_1LE1RE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LC_0RD0RE_0LG0RF_1RE1LE_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1469_01 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RA_1LF1LE_1RD0LF_1LG0LD_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1469_02 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RC_1LE1RB_1LF0RG_1RC0LF_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LC_1RE1LB_1RF0LG_1LC0RF_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1469_03 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LE_1RF1LC_0LD1LG_0RA0RF_0LG0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1469_04 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LC_0LB0RD_1LF0LC_1LG0RG_0LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1469_05 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RC_0LG1RE_1LF0LC_1LB0LG_0RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1469_06 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1RF_1LE1RE_1RD0LF_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD1LF_1RE1LE_1LD0RF_0LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1469_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1RD_0RB1RE_1LF1RE_1LB0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RC1LD_0LB1LE_1RF1LE_1RB0RF_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1469_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RD_1RA0RE_1LF1RE_0LD0LF_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LD_1LA0LE_1RF1LE_0RD0RF_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1469_09 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LG_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RG_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1469_10 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RF_1LE1RD_1LB0LE_1RB0LB_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LF_1RE1LD_1RB0RE_1LB0RB_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1469_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB0LE_1RF1RC_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1469_12 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1RB0LG_1LE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1469_13 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RC_0LD1LE_1RF0LE_0RG1RA_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LC_0RD1RE_1LF0RE_0LG1LA_1LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1469_14 : ~halts (TM_from_str "1RB---_1RC1LD_1LD1LA_1LC1LE_1RG0LF_0LE1LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1469_15 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RC_1LE1RE_0RF0LF_1LA1RE_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1469_16 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LF0LE_0LD1LC_0RA1RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_0RF0RE_0RD1RC_0LA1LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1469_17 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD1RD_0RA1LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD1LD_0LA1RC_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1469_18 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_1LE1RE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_1RE1LE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1469_19 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LB_1RE1LE_0LF0RE_0LA1LG_0LC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1469_20 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RE0RD_1RE---_1LF1RC_1LG0LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_0LE0LD_1LE---_1RF1LC_1RG0RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1469_21 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LG1LD_1LA1RG_1RD1RF_0RD---_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RG1RD_1RA1LG_1LD1LF_0LD---_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1469_22 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RB1LC_1LE0RE_1LF1RE_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LD_1LB1RC_1RE0LE_1RF1LE_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1469_23 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_1LA1LF_0RG1RF_1RE0RF_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LE_1RA1RF_0LG1LF_1LE0LF_0RD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1469_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_0RE1RG_---1LF_1LA0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_0LE1LG_---1RF_1RA0LA_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
