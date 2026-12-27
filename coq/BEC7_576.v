(* BEC7_576.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 576) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_576_00 : ~halts (TM_from_str "1RB---_0LC1RC_0RE0LD_1LC0LB_1RF1LA_0RG0RE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_0LE0RD_1RC0RB_1LF1RA_0LG0LE_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_576_01 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RD_1LB1LE_0RF1RE_0LB0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LD_1RB1RE_0LF1LE_0RB0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_576_02 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RF_1LB0RG_0LB0RG_1RA0LF_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LF_1RB0LG_0RB0LG_1LA0RF_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_576_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RG_0RE1LB_0LB1RF_1RC0RE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LG_0LE1RB_0RB1LF_1LC0LE_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_576_04 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RD_1RC0LE_0RG0LF_0LG1LF_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_576_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LE_1LE0RF_0RD0LC_1RG0LG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RE_1RE0LF_0LD0RC_1LG0RG_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_576_06 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0RF_1LE1LG_0RF0LE_1LD1RG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_0RD0LF_1RE1RG_0LF0RE_1RD1LG_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_576_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_0LD1LE_1LF0RG_1LA1LE_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LG_0RD1RE_1RF0LG_1RA1RE_0LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_576_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RF_1RB0LE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LF_1LB0RE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_576_09 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RE_1LE1RC_0RG0LF_1LE0LF_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1LD0LE_1RE1LC_0LG0RF_1RE0RF_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_576_10 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LD_1RE1LD_0LA1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_576_11 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LC_0LE1RE_1LA0RG_1LB1LF_0RE1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_576_12 : ~halts (TM_from_str "1RB---_1LC0RA_0RE1RD_1LE1RD_1LF0LE_0RF1RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LE1LD_1RE1LD_1RF0RE_0LF1LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_576_13 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_0RB1RE_1LF1RE_0LC0LF_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_0LB1LE_1RF1LE_0RC0RF_1LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_576_14 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LC_1RE1LG_1RF1LD_0LD0RB_0LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_576_15 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC1RF_1LB0RD_1LD1RE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC1LF_1RB0LD_1RD1LE_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_576_16 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LB_0LC1RE_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_576_17 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1LD_0LE0LG_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_576_18 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1LD_0LE1RB_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_576_19 : ~halts (TM_from_str "1RB---_1LC1LG_1RC0LD_0LC1LE_0RG0RF_1RA0LF_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LC0RD_0RC1RE_0LG0LF_1LA0RF_1RD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_576_20 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE1LE_1RF1RB_0RE0RG_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE1RE_1LF1LB_0LE0LG_1RE1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_576_21 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1RA0RF_1RD0RG_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LD0LG_0LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_576_22 : ~halts (TM_from_str "1RB---_1LC1RF_0LG0LD_0LE1LE_1LA1LD_0RB0RF_1RF0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_576_23 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC1RD_1RB0LF_0LE1LC_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC1LD_1LB0RF_0RE1RC_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_576_24 : ~halts (TM_from_str "1RB---_1RC0LE_0LC0LD_1LF1LE_0LB0RF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.
