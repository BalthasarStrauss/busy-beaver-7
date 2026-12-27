(* BEC7_598.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 598) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_598_00 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LB_1LE0LE_0LF1LF_1LA1LE_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_598_01 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC0RD_0RB0LF_0LE0LA_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC0LD_0LB0RF_0RE0RA_1LE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_598_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LG_0LB0RE_0RD1LF_1LB1LA_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_598_03 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1LG_1LE1LA_0LF1LD_1RB0LE_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD1RG_1RE1RA_0RF1RD_1LB0RE_0LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_598_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RC_1LE0LD_0RF1RC_0RA1RF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LC_1RE0RD_0LF1LC_0LA1LF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_598_05 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RF_1LE0RD_0LE0LF_1RC0LG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LF_1RE0LD_0RE0RF_1LC0RG_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_598_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RE0LD_1LC1RE_1LB1RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LE0RD_1RC1LE_1RB1LA_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_598_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE1RD_0RC0LE_1LE0RB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RE1LD_0LC0RE_1RE0LB_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_598_08 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE1RD_1LB0LE_0RB1LE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE1LD_1RB0RE_0LB1RE_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_598_09 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LG1RF_1LG0RC_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_598_10 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1LE_1LA1LB_1RG0LF_0LE0LD_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_598_11 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RB_1RE1RD_1LF0RD_0RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1LD1LB_1LE1LD_1RF0LD_0LA0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_598_12 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RD1RC_1LE1RF_1LA0RA_---1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_598_13 : ~halts (TM_from_str "1RB0LA_0LC1RE_---1LD_1LA1LC_1RF0RE_0LG0RE_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D E F [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_598_14 : ~halts (TM_from_str "1RB0LA_0RC1LE_0RD0RF_1LA1RD_0LB1LE_---1RG_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RE_0LD0LF_1RA1LD_0RB1RE_---1LG_1RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_598_15 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RG_1RB0RF_1RG1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LG_1LB0LF_1LG1RB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_598_16 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RG_1RB1RF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LG_1LB1LF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_598_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_1RC0RE_1RF0RF_0LC1RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_1LC0LE_1LF0LF_0RC1LE_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_598_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_1RC0RE_1RF0RF_0LC1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_1LC0LE_1LF0LF_0RC1LE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_598_19 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RD0LC_0RE0RF_0RG1LC_1RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1LD0RC_0LE0LF_0LG1RC_1LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_598_20 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD1LE_0RA1LA_1LC0RE_1RB0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD1RE_0LA1RA_1RC0LE_1LB0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_598_21 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_0RB0RF_1RA1LF_---1LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_598_22 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LA1LD_1LE1LC_1RB0LD_0RB1RG_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_598_23 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1LC_1RB---_0RE1RF_1LA1LG_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_598_24 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0LA_1RE1LC_1LC0RF_1RD0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
