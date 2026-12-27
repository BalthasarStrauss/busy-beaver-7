(* BEC7_1729.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1729) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1729_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LC_1RE0RF_1RA1RG_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RC_1LE0LF_1LA1LG_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1729_01 : ~halts (TM_from_str "1RB---_0LC0LE_1LD0RC_1RE0LD_0RF1RE_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RD0LC_1LE0RD_0LF1LE_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1729_02 : ~halts (TM_from_str "1RB---_0LC0RG_0LD0LC_1RE1LF_1LF0RB_1LD0LF_0RA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1729_03 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0RB_1LE1RD_0LF0LE_0RA0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD0LB_1RE1LD_0RF0RE_0LA0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1729_04 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LB_0RE1RF_1LC0RG_0LB1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RB_1LD0RB_0LE1LF_1RC0LG_0RB1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1729_05 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LC_0RE0RD_1LF1RE_0LG0LB_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1729_06 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LA0LG_1RF0RC_0RA0RF_0RF1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1729_07 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_1LA0LE_1RF1LC_0RB0RG_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1729_08 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_0RG0LE_1RF1LE_0RG0RF_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1729_09 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1LG0LE_1RF1LE_0RD0RF_0LC0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1729_10 : ~halts (TM_from_str "1RB---_0LC1RE_0LF0LD_1LA0RE_1RC0RE_1LG1LF_1RB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1729_11 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RD_1RA0RF_1LD0RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LD_1LA0LF_1RD0LG_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1729_12 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RC_1LF0LE_0RG0LE_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LC_1RF0RE_0LG0RE_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1729_13 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RD_1RE0RF_1LF0RG_0LB1LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LD_1LE0LF_1RF0LG_0RB1RB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1729_14 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RB_1RE1RB_1LF1RE_1LA0LF_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LB_1LE1LB_1RF1LE_1RA0RF_1RF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F A [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1729_15 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RF_1LE0RA_1LF1RE_0LB0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LF_1RE0LA_1RF1LE_0RB0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1729_16 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RD_1LE1RF_0LE0LF_1RB0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LD_1RE1LF_0RE0RF_1LB0LG_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1729_17 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1729_18 : ~halts (TM_from_str "1RB---_0RC1LB_1RD1LC_1LE1LF_0LC1LA_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1729_19 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LE_1LE0RF_0RD0LC_1RG1LA_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RE_1RE0LF_0LD0RC_1LG1RA_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1729_20 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RB_0LE0RB_1LF1RA_1RG0LF_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LB_0RE0LB_1RF1LA_1LG0RF_0LD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1729_21 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_1LE1RA_0LF0LE_0RA1RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_1RE1LA_0RF0RE_0LA1LG_0RD0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1729_22 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0RF_1RE0LD_1LC1LB_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0LF_1LE0RD_1RC1RB_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1729_23 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LC_0RD1RE_1LF0RE_0LB1LG_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1729_24 : ~halts (TM_from_str "1RB---_1LB1RC_1RA0RD_1LE1RD_1RF0LC_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1LA0LD_1RE1LD_1LF0RC_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.
