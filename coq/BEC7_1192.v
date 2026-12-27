(* BEC7_1192.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1192) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1192_00 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB0RE_1LF1LF_1LG0RG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1192_01 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LF_0LB0LE_0RA1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1192_02 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LB_1LA1LF_0LE1LG_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1192_03 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE1RD_0LG0LF_1RF0LG_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1192_04 : ~halts (TM_from_str "1RB---_1RC1LC_0LD1RE_0LA1LD_1LB0LF_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1192_05 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1LB0LG_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1192_06 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RC_0LE0LD_0RF1RB_1RG1RA_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD1LC_0RE0RD_0LF1LB_1LG1LA_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1192_07 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RD_0RG1LE_0LF0LE_0RA1RC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LD_0LG1RE_0RF0RE_0LA1LC_0RF0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1192_08 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RD_1RG0LE_1LD0LF_1RG1LE_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LD_1LG0RE_1RD0RF_1LG1RE_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [0;1;1;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1192_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_1RA0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_1LA0RG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1192_10 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1RD_0RC1LB_1LD1LB_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1LD_0LC1RB_1RD1RB_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1192_11 : ~halts (TM_from_str "1RB0LA_0LC1RD_---1LD_0LE0RG_1RD1LF_1LA0LB_0RD0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1192_12 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RG0LD_0RE1LC_1LA1RE_0RC0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_1LG0RD_0LE1RC_1RA1LE_0LC0LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1192_13 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA---_0RB1RF_1RG0LC_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA---_0LB1LF_1LG0RC_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1192_14 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RG_1LE1RE_0RB0LD_1LA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LG_1RE1LE_0LB0RD_1RA1LF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1192_15 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_---1RF_1RB0RD_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_---1LF_1LB0LD_1LF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1192_16 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_1RF1RF_1RB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_1LF1LF_1LB0LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1192_17 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD0RE_1LA1RD_---0RF_1LC1RE_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD0LE_1RA1LD_---0LF_1RC1LE_1RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1192_18 : ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA1RG_1LC0RF_1LC0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LA_0RD1LE_1RA1LG_1RC0LF_1RC0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1192_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0RA_1RF0LE_1RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0LA_1LF0RE_1LG---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1192_20 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RC_1LA1RE_1RF0RG_0RD1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LC_1RA1LE_1LF0LG_0LD1RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1192_21 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LB_1RB0RF_1RG---_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RB_1LB0LF_1LG---_1RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1192_22 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_0LB0RG_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_0RB0LG_1LB0RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1192_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RB1LC_---1RF_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LB1RC_---1LF_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1192_24 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RC_0LE0LF_1LF1LE_0RA0LG_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E C D [0] [0] [1;1] [1;1] 5000%N. Qed.
