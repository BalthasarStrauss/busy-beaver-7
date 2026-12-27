(* BEC7_630.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 630) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_630_00 : ~halts (TM_from_str "1RB---_1RC1LF_0LD1RE_1LB1LD_1RC0RE_1LA0LG_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_630_01 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LE_1RB0LC_1LD0RG_0LC1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RD1RE_1LB0RC_1RD0LG_0RC1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_630_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD1RD_0RA1LC_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD1LD_0LA1RC_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_630_03 : ~halts (TM_from_str "1RB0LA_0LC---_0RD1LD_1RE0RG_1LF1RC_1LA1RF_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LD1RD_1LE0LG_1RF1LC_1RA1LF_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_630_04 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE1RF_1RB0RB_0RG---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE1LF_1LB0LB_0LG---_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_630_05 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_1RA1RF_1LB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_1LA1LF_1RB0LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_630_06 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD1RE_1LA1RD_---0RF_1RG0RE_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1RD1LE_1RA1LD_---0LF_1LG0LE_1RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_630_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_1RA0RF_1RE0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_1LA0LF_1LE0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_630_08 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1LE_1LA1RF_0RD---_1RD1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1RE_1RA1LF_0LD---_1LD1LG_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_630_09 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1LE_1LA0RD_0RD---_1RB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1RE_1RA0LD_0LD---_1LB0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_630_10 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1LE_1LA1RD_1RC0RB_0LG0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1RE_1RA1LD_1LC0LB_0RG0LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_630_11 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1LB0RG_1RB0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1RB0LG_1LB0RB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_630_12 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA1RD_1RF0RG_1LD0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0LC_1LE0RD_1RA1LD_1LF0LG_1RD0LC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_630_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RG_1RB1RF_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LG_1LB1LF_0LC1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_630_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1LF0RC_1RB1RF_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1RF0LC_1LB1LF_1RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_630_15 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1LA_1RF1RE_0RC0RE_---1LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1RA_1LF1LE_0LC0LE_---1RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_630_16 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LD0LC_0RE0RG_1RD1RF_1LB---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_0RD0RC_0LE0LG_1LD1LF_1RB---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_630_17 : ~halts (TM_from_str "1RB0LA_1LC1LB_0RE1LD_1LA1RE_1RD0RF_0RG0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RB_0LE1RD_1RA1LE_1LD0LF_0LG0LD_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_630_18 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD1LE_1RG1LA_1RG0RF_---0RD_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD1RE_1LG1RA_1LG0LF_---0LD_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_630_19 : ~halts (TM_from_str "1RB0LB_0LC1LG_1LD1LB_1RE1LD_0RF0RE_0LA1RE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_630_20 : ~halts (TM_from_str "1RB0LB_0RC---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_630_21 : ~halts (TM_from_str "1RB0LB_0RC1LA_0LD1RE_1LB0LG_1LC1RF_0RE0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_0RD1LE_1RB0RG_1RC1LF_0LE0LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_630_22 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0LC_1LB0RE_0RF1LE_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0RC_1RB0LE_0LF1RE_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_630_23 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE1LD_1LC0LD_1RB1RE_0RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE1RD_1RC0RD_1LB1LE_0LA0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_630_24 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RD0LC_1RE1RF_1LA1RC_1RG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_0LD0RC_1LE1LF_1RA1LC_1LG---_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
