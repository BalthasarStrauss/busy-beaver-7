(* BEC7_467.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 467) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_467_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_0RF1RG_1LC1RF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_0LF1LG_1RC1LF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_467_01 : ~halts (TM_from_str "1RB---_0LC0LD_1LF1LD_0LE0RF_0LC0LD_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_467_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE1LD_0RB0LF_1LB0LG_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_467_03 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE1LD_1RA0LF_1LB1LG_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_467_04 : ~halts (TM_from_str "1RB---_0LC1RE_1RB1LD_1LC0LG_0RE0RF_1RB0RA_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_467_05 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LG_1LE0RA_1LF1RE_0LB0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RG_1RE0LA_1RF1LE_0RB0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_467_06 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_0LE1RG_0LF1LE_1LC0LC_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_467_07 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RC_0LD1LE_1RB0RF_1RG0LC_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LC_0RD1RE_1LB0LF_1LG0RC_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_467_08 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1RC_1LE0RD_1RB0LE_0LG0RG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0RD1LC_1RE0LD_1LB0RE_0RG0LG_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_467_09 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0RA_1RA0LF_0LE0LB_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0LA_1LA0RF_0RE0RB_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_467_10 : ~halts (TM_from_str "1RB---_1LC0LA_1LF0LD_0LE0RG_0RF0LB_1RD1LC_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_467_11 : ~halts (TM_from_str "1RB---_1LC0LA_1RD0LC_0RD0RE_1LE0LF_0RB1LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=11 *)
Lemma bec7_467_12 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_1LA1LG_1LB1RF_0RF1RE_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_467_13 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1LC1LF_0RA1RE_1LB1RG_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LE1RD_1RC1RF_0LA1LE_1RB1LG_1LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_467_14 : ~halts (TM_from_str "1RB---_1LC0RA_0LE0LD_0LC0RD_1RE0RF_0LG1RF_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RE0RD_0RC0LD_1LE0LF_0RG1LF_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_467_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RC1RF_1RA0RG_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LC1LF_1LA0LG_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_467_16 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1RD_1LF0RE_0RB0RF_0LA1LG_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1LD_1RF0LE_0LB0LF_0RA1RG_1LC1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_467_17 : ~halts (TM_from_str "1RB---_1LC0RF_0LC0LD_1RE1RB_1RD1LG_0RB1RF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RC0RD_1LE1LB_1LD1RG_0LB1LF_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=01 d1=1 *)
Lemma bec7_467_18 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_0LB0RC_1RF0LE_0RF0RA_0LD1LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_467_19 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC0RA_1LB1RF_1RC1RC_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC0LA_1RB1LF_1LC1LC_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_467_20 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RA0RE_0RF1RC_1LF1LG_0RD0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_467_21 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_0LB0LC_0LG1RF_0RE0RF_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B F E [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_467_22 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_0LB0LD_0LG1RF_0RE0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B F E [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_467_23 : ~halts (TM_from_str "1RB---_1LC1LF_0RD0RC_1LE0LG_0LF1LA_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_467_24 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0RC_1LE0LF_1LA1LF_0LD0RG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.
