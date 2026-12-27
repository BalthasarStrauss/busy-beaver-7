(* BEC7_1171.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1171) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1171_00 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RE_1LA1RD_---1RF_0RG1LB_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LE_1RA1LD_---1LF_0LG1RB_1RC1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1171_01 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA1RD_---0RF_1LA0RE_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA1LD_---0LF_1RA0LE_1RC1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1171_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA0RA_0RF1RG_---1RE_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA0LA_0LF1LG_---1LE_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1171_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_---1RF_1RB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_---1LF_1LB0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1171_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LB_1LD1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RB_1RD1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1171_05 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RE_1RB1RF_0LC0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LE_1LB1LF_0RC0LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1171_06 : ~halts (TM_from_str "1RB0LA_1LC---_1LE1LD_0LE0RF_0RF1LA_0RG0RC_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1RE1RD_0RE0LF_0LF1RA_0LG0LC_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1171_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RG_1RB1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LG_1LB1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1171_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_0RG1RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_0LG1LF_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1171_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF0RC_1RB1RF_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF0LC_1LB1LF_1LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=001 *)
Lemma bec7_1171_10 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RE0LD_0RB1LG_1LA1RF_0RE0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LE0RD_0LB1RG_1RA1LF_0LE0LC_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1171_11 : ~halts (TM_from_str "1RB0LA_1RC1LE_1RD0RC_0LB0RG_1RA1LF_0LA1LF_---0RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1171_12 : ~halts (TM_from_str "1RB0LB_0RC---_0RD0RA_1RE0LF_1LF1RD_0RA0LG_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_0LD0LA_1LE0RF_1RF1LD_0LA0RG_1RE1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G E [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1171_13 : ~halts (TM_from_str "1RB0LB_1LC0LD_1RF1LA_---1LE_1RF0LD_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1171_14 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD1LC_0LE0RD_1RC1LA_0LG1LB_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1171_15 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD1LC_0LE0RD_1RC1LA_0LG1LB_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1171_16 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD0RC_0LE0RD_1LF---_1LG0LB_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1171_17 : ~halts (TM_from_str "1RB0LC_0RC0LD_1RD1LF_1RE0LG_0LA0RC_1LA---_1LD0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1171_18 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0LB_---1RE_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1171_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LC_1LB---_1RB0RF_0RC0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RC_1RB---_1LB0LF_0LC0LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1171_20 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA0LD_1RE1LD_1RC1LF_---0LE_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1171_21 : ~halts (TM_from_str "1RB0LC_1LC1LB_1LD0LB_0RD1RE_1LG0RF_0RE1RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1171_22 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE1LD_1RE0LG_1LA1LE_1LA0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1171_23 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_1LE0LA_1RB1LB_0RF0RG_1RB1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1171_24 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_1RA0RE_1RF1LG_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_1LA0LE_1LF1RG_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
