(* BEC7_202.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 202) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_202_00 : ~halts (TM_from_str "1RB---_1LC1RD_1LA0LB_0LC1LE_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_202_01 : ~halts (TM_from_str "1RB---_1LC1RE_0LF1LD_0RB0RA_0RB0RD_1LG0LC_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF1RD_0LB0LA_0LB0LD_1RG0RC_0LD0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_202_02 : ~halts (TM_from_str "1RB---_1LC1RE_0RA1LD_1RE1RF_1RB1RC_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA1RD_1LE1LF_1LB1LC_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=001 *)
Lemma bec7_202_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0RD_1RA0LE_1LB0LC_1RG1LD_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD0LD_1LA0RE_1RB0RC_1LG1RD_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F E E (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_202_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0LD_0LE0LF_1RF0RF_1LB0LA_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_202_05 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LC_0LF1LE_1LD0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_202_06 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RA_1LE1RB_1LF0LE_0LG0LB_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LA_1RE1LB_1RF0RE_0RG0RB_1RB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_202_07 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1LF0LE_0LC1LE_1LB0LG_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G A [1] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_202_08 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1RA1RE_1LF0RE_0LF0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1LA1LE_1RF0LE_0RF0RG_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_202_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RC_0LE1LB_1LE0LF_1LG1LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_202_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_1LE0LD_1RB0LF_0LG1LE_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LA_1RE0RD_1LB0RF_0RG1RE_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_202_11 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0RF_1RE0RA_1LF1RD_0LG0LF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0LF_1LE0LA_1RF1LD_0RG0RF_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_202_12 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RF_0LE0LG_0RG1LF_1RC0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LF_0RE0RG_0LG1RF_1LC0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_202_13 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RE_1RA1RE_1LF0RE_0LF0LD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LE_1LA1LE_1RF0LE_0RF0RD_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_202_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1LE0LE_0RF0LD_1RD1RA_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1RE0RE_0LF0RD_1LD1LA_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_202_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LE0LE_0RF0LD_1RD1RA_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RE0RE_0LF0RD_1LD1LA_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_202_16 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LF_1LD0LE_1LA1RD_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_202_17 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LF_0LB0LE_0RE1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_202_18 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LF_1LE0RF_1LC0RG_0LC1RA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD0RF_1RE0LF_1RC0LG_0RC1LA_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_202_19 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RB_0LD1LE_1LF1LE_1RB0LD_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_202_20 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA1RD_0RB1RF_1LF---_1RD0RG_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RA1LD_0LB1LF_1RF---_1LD0LG_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_202_21 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LD1LB_1RE1LA_1RA0RD_---1RG_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RD1RB_1LE1RA_1LA0LD_---1LG_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_202_22 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD0RB_1LA1RD_1LC1RF_---0RG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD0LB_1RA1LD_1RC1LF_---0LG_1RA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_202_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RB_1LD1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LB_1RD1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_202_24 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_1RB1RF_0RG---_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_1LB1LF_0LG---_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.
