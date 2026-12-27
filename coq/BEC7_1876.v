(* BEC7_1876.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1876) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1876_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1RC_1LD0LE_1RB0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RF_1RA1LC_1RD0RE_1LB0LB_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1876_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RE0LD_0LC1LB_1RA0RF_0RG1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LE0RD_0RC1RB_1LA0LF_0LG1RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1876_02 : ~halts (TM_from_str "1RB0LE_1LC1RB_0LD0LC_1RE1RB_0RF0RC_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_0RD0RC_1LE1LB_0LF0LC_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1876_03 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RB_0LE0LD_1RF0RB_1RE0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LB_0RE0RD_1LF0LB_1LE0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1876_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RF_0LG0RA_1LC---_1RA1RD_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1876_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LC_1LA0RD_1LC0LF_---1LE_0LD1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1876_06 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1RC0LF_0LG1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1876_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LF0LG_0RD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1876_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1RE_1LF1LG_---0LE_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1876_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE0RD_1LF1LA_0LA1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1876_10 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF1LF_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1876_11 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RE1LD_0RB0LA_1RB1LE_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1876_12 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_1LE1LA_1RD---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1876_13 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LD0RC_0LE1LD_1RF1LG_1RC0LC_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1876_14 : ~halts (TM_from_str "1RB0LF_0LC1RF_0RC0RD_1LE1LG_1LA---_1RD1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1876_15 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RF_1LE0RA_1RB0LE_---1RG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LF_1RE0LA_1LB0RE_---1LG_0RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1876_16 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RG_1RE1LF_1LA---_0LA1LF_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LG_1LE1RF_1RA---_0RA1RF_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1876_17 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_1RE1RD_1LA0RD_0LA1LE_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_1LE1LD_1RA0LD_0RA1RE_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1876_18 : ~halts (TM_from_str "1RB0LF_1LC---_1LD1RC_1LE0LD_0RF0RA_0RG1RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1RD1LC_1RE0RD_0LF0LA_0LG1LE_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1876_19 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RC_1LF0LC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LB_1LE0LC_1RF0RC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1876_20 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RC_1RF0LC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LB_1LE0LC_1LF0RC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1876_21 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RG_1RE0RG_1LA0LC_0LA1RE_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LG_1LE0LG_1RA0RC_0RA1LE_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=10 d1=11 *)
Lemma bec7_1876_22 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0RG_1LF1RE_1RD0RD_0LA1LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD0LG_1RF1LE_1LD0LD_0RA1RA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1876_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LG0RA_1LA---_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1876_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LG0RA_1LA---_0RC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
