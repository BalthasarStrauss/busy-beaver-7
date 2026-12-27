(* BEC7_1295.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1295) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1295_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LE0LE_0RF0LD_1RG1RA_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1RE0RE_0LF0RD_1LG1LA_1RE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1295_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1RA0RG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1LA0LG_0RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1295_02 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RF_0LE0RB_0RF0LE_0LG1RA_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LF_0RE0LB_0LF0RE_0RG1LA_1RE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1295_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_0RE0LD_1LC1RF_0RB1RF_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_0LE0RD_1RC1LF_0LB1LF_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1295_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_0RG0RE_1RB0LF_1LG1LE_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1295_05 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LD1LE_0LF1RC_1LA0LG_1LF1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1295_06 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LF_0LB0RD_0LA0LF_1RG0LC_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1295_07 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_0LE0RC_0LF0LF_0LB1LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1295_08 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_0LE0RC_1RD0LF_0LB1LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1295_09 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RA_1LE0RD_0LE0LF_1RF1RG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LA_1RE0LD_0RE0RF_1LF1LG_1RE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1295_10 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1LF0LE_0LD1LC_0LG1RA_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1RF0RE_0RD1RC_0RG1LA_1LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1295_11 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_---1RF_1RG0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LA_---1LF_1LG0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1295_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RD_1RE1RG_1LF0RA_---1LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LD_1LE1LG_1RF0LA_---1RA_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1295_13 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RD_0LF0RF_1RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LD_0RF0LF_1LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1295_14 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0RF_1LE1RB_0RC0LD_1LA1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0LF_1RE1LB_0LC0RD_1RA1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1295_15 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RG_---1RF_1RB0RD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LG_---1LF_1LB0LD_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1295_16 : ~halts (TM_from_str "1RB0LA_1LC---_0LG0LD_0RE0RD_1RF0LC_1RG1RD_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0RG0RD_0LE0LD_1LF0RC_1LG1LD_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A D [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1295_17 : ~halts (TM_from_str "1RB0LA_1LC---_1RF1LD_1RE0LE_1RB0RC_1RG1RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LF1RD_1LE0RE_1LB0LC_1LG1LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1295_18 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LD1LA_1RE1RF_0LC0RD_1RD0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_1RD1RA_1LE1LF_0RC0LD_1LD0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1295_19 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RE0LD_1LB0LG_1RF0LE_0RF0RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1295_20 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1LF0LE_0LD1RD_1LB1LC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1RF0RE_0RD1LD_1RB1RC_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1295_21 : ~halts (TM_from_str "1RB0LA_1RC1RE_0LD0RC_1LE1LA_1RB0RF_0RG0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_0RD0LC_1RE1RA_1LB0LF_0LG0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1295_22 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LE0LD_0LE---_1RF1LE_0RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1295_23 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_0RA1LC_1RA1LF_---1LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1295_24 : ~halts (TM_from_str "1RB0LB_1RC0RD_0LC1LA_1RE---_1RE1RF_1LG0RC_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LD_0RC1RA_1LE---_1LE1LF_1RG0LC_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
