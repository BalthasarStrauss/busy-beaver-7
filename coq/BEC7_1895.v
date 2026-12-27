(* BEC7_1895.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1895) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1895_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0LF_1RF0RB_1RD0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0RF_1LF0LB_1LD0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1895_01 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE1LD_1RD0RF_1LB1RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE1RD_1LD0LF_1RB1LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1895_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RA_1LG1RF_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LA_1RG1LF_1RF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1895_03 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_0LB1RE_1LD0RF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1895_04 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1LE1LC_0RF0RG_0LB0RG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1RE1RC_0LF0LG_0RB0LG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1895_05 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RE_0RG1LB_1RF0RF_1LC0LA_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LE_0LG1RB_1LF0LF_1RC0RA_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1895_06 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB1LD_1LA1LF_1LD0LC_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1895_07 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_1LE0LD_0RE1RF_1LE0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_1RE0RD_0LE1LF_1RE0LG_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1895_08 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0RC_1LA1LE_1LF1LC_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=001 *)
Lemma bec7_1895_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_1LG0LE_1LD0LF_0LD1RC_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E B C [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1895_10 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LF0LE_0LG0LF_1RE1LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1895_11 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RG_1LE1RC_1LF1RA_0RD0LF_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LG_1RE1LC_1RF1LA_0LD0RF_0LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1895_12 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RC_1LE1RE_1LF1RB_1RC0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LC_1RE1LE_1RF1LB_1LC0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1895_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LC1RD_0RB1LE_1LF1RE_1LB0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RC1LD_0LB1RE_1RF1LE_1RB0RF_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1895_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD0LE_1LA1LF_1LE1LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD0RE_1RA1RF_1RE1RA_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1895_15 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RB_0LE1LB_1RA1LF_1RC0LF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LB_0RE1RB_1LA1RF_1LC0RF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1895_16 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LG0LF_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1895_17 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1RE1RD_0LF1LE_1LA1LG_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1895_18 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RC_0LE0LD_1RE0RF_1LG1RF_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LC_0RE0RD_1LE0LF_1RG1LF_0RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1895_19 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RB_0LE0RB_0RF0LE_0LG1RA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LB_0RE0LB_0LF0RE_0RG1LA_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1895_20 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_0LB0RB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_0RB0LB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1895_21 : ~halts (TM_from_str "1RB0LA_0LC---_0RE0LD_0RB1LA_1RF0RD_1RG1RE_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LE0RD_0LB1RA_1LF0LD_1LG1LE_0RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1895_22 : ~halts (TM_from_str "1RB0LA_0LC---_1RF1LD_1RE0RF_1LG0RB_0RD0LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1LF1RD_1LE0LF_1RG0LB_0LD0RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1895_23 : ~halts (TM_from_str "1RB0LA_0LC1LC_0RD1RC_1LE1RF_1LA0RA_---1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RC_0LD1LC_1RE1LF_1RA0LA_---1LG_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1895_24 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RD_1LA0LE_1RF1RE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1LD_1RA0RE_1LF1LE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
