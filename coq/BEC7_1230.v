(* BEC7_1230.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1230) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1230_00 : ~halts (TM_from_str "1RB---_0LC0RB_0RD1LD_0LE1LD_1RA0LF_1LG0LF_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1230_01 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_0LE1LD_1RA0LF_1RG1LC_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1230_02 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_1LE1RD_1LF0LE_0RC0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RG_1RE1LD_1RF0RE_0LC0LG_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1230_03 : ~halts (TM_from_str "1RB---_1LB1RC_0RA0RD_1RE0LF_1RF0RF_0LG0RC_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LA0LD_1LE0RF_1LF0LF_0RG0LC_0LD1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1230_04 : ~halts (TM_from_str "1RB---_1LC0LC_0RD1RC_1LE0RG_1LF---_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LD1LC_1RE0LG_1RF---_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1230_05 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0RG_1RF0LE_0RF1RC_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1230_06 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0RE_1RC0LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1230_07 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_1LE0LD_0RE1RF_1LE0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_1RE0RD_0LE1LF_1RE0LG_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1230_08 : ~halts (TM_from_str "1RB---_1LC0RB_0LG1RD_1RE1LD_0RF0RE_1LF1LA_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1230_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1RE0LD_0LE0RF_1RG1RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1LE0RD_0RE0LF_1LG1LA_0RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1230_10 : ~halts (TM_from_str "1RB---_1LC1LD_1LE0LD_0RA0LB_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1230_11 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RG_0RF1RF_1LD1RF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LG_0LF1LF_1RD1LF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1230_12 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1RA0RF_1RE0RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LE0LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1230_13 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RD1RE_1RF1LE_0RA0RG_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LD1LE_1LF1RE_0LA0LG_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1230_14 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LC_0RG0LF_1RG0RD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RC_0LG0RF_1LG0LD_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1230_15 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_1LB1LE_1RB0RF_0RC0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_1RB1RE_1LB0LF_0LC0LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1230_16 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RG_1LB1LE_0RF0LB_0RC1RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LG_1RB1RE_0LF0RB_0LC1LF_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1230_17 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RG_1LA1LE_1LF0RF_1LB1LF_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1230_18 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE1RD_1LF0LE_0RF1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE1LD_1RF0RE_0LF1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1230_19 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1230_20 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RB_0LE0LG_1RA1LF_0RG0LF_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1LD1LB_0RE0RG_1LA1RF_0LG0RF_0RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1230_21 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RG_0LE0RB_1LF1RB_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LG_0RE0LB_1RF1LB_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1230_22 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RB_0LE1LB_1LC1LF_1RC0LF_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LB_0RE1RB_1RC1RF_1LC0RF_0LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1230_23 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_0LE0LF_1LD1LA_1RB0LG_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1230_24 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0RC_1RF0LE_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
