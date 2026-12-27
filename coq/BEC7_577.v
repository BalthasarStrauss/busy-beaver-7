(* BEC7_577.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 577) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_577_00 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LC_1LE0RD_0RG0RB_1LG1LB_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_577_01 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_0RC1RE_1LF1RE_0LD0LF_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_0LC1LE_1RF1LE_0RD0RF_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_577_02 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RC_1LE0RG_0LD1LF_1LC0LF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1LD1LC_1RE0LG_0RD1RF_1RC0RF_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_577_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RE0LD_1RF1RB_1LC1RA_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LE0RD_1LF1LB_1RC1LA_0RE0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_577_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0RE0LD_1LC1LB_1RC0LG_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_0LE0RD_1RC1RB_1LC0RG_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_577_05 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB0LE_1RF0LB_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_577_06 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RG_1LB0LE_1LB1LF_0LB0LA_0RF0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_577_07 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LF_1RE1LD_0LC0RE_0LG0RC_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_577_08 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RE_1LE0LC_0LF0RB_1LG0RC_1LA1LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F B (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_577_09 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_1RC1RG_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_1LC1LG_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_577_10 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RE_1LA1RD_1RF0RE_1RG0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LE_1RA1LD_1LF0LE_1LG0LC_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_577_11 : ~halts (TM_from_str "1RB0LA_0LC0RF_---0RD_1LE0RF_1LA1RE_1RD1RG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_---0LD_1RE0LF_1RA1LE_1LD1LG_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_577_12 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RD1RC_1LE1RE_1LA1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LC_0LD1LC_1RE1LE_1RA1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_577_13 : ~halts (TM_from_str "1RB0LA_0RC0LA_1LD1RE_0LD1LB_1RF---_1RG0RF_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RA_1RD1LE_0RD1RB_1LF---_1LG0LF_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_577_14 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RE_1LA1RD_0RB0RE_0LA1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LE_1RA1LD_0LB0LE_0RA1RG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_577_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RF_1RE1LA_1LD0RA_---1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LF_1LE1RA_1RD0LA_---1LG_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_577_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_1RF0LC_1LB0RG_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_1LF0RC_1RB0LG_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_577_17 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0LF_1RB0RF_1RG1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0RF_1LB0LF_1LG1RB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_577_18 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_1RB0RF_1RG0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_1LB0LF_1LG0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_577_19 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1LG0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1RG0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_577_20 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_1RF0LC_1LB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_1LF0RC_1RB0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_577_21 : ~halts (TM_from_str "1RB0LA_1LC---_1LG1RD_0RF0LE_0LG1LF_1RC0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1RG1LD_0LF0RE_0RG1RF_1LC0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_577_22 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA1LC_0RG0RE_1LA1RF_1RE0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA1RC_0LG0LE_1RA1LF_1LE0LD_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_577_23 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RD1RC_1LE1RE_1LA0RF_0RE0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LD1LC_1RE1LE_1RA0LF_0LE0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_577_24 : ~halts (TM_from_str "1RB0LA_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RG0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LG0RC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.
