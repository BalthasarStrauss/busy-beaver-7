(* BEC7_1447.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1447) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1447_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE1LD_0RB1RF_1LG0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE1RD_0LB1LF_1RG0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1447_01 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0RF0LD_1RA0RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0LF0RD_1LA0LG_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1447_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_1RG1RF_0RG0LA_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_1LG1LF_0LG0RA_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1447_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1RG_0RF1RD_1LA1RE_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1LG_0LF1LD_1RA1LE_0LA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1447_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1LD_0LE0LB_1LC0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1447_05 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1RE_1LE1RC_0RG0LF_0LD0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1LD1LE_1RE1LC_0LG0RF_0RD0RE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1447_06 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1RG0LC_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1447_07 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_0LB1LE_1LB1LC_0RC0RA_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat G F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1447_08 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_1RB1LE_1LA1LC_0RC0LG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1447_09 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC0LE_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC0RE_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1447_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1LG0LE_1LC0RA_0LE0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1447_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0LA1LE_1RD0LF_0RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1447_12 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RC_0LF1LE_1LF1LA_1LF0LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1447_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_1LE0LD_1RB0LF_0LG1LE_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LA_1RE0RD_1LB0RF_0RG1RE_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1447_14 : ~halts (TM_from_str "1RB---_1RC0RC_0LD0RB_0RG0LE_1LC0LF_0LG1LF_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1447_15 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RB_0LE1RG_1LF0RB_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LB_0RE1LG_1RF0LB_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1447_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_0RE0LD_0RF1RE_0LG0RG_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_0LE0RD_0LF1LE_0RG0LG_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1447_17 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE1RD_1LB0LE_0RB1RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RE1LD_1RB0RE_0LB1LD_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=01 d1=1 *)
Lemma bec7_1447_18 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1LF_1LD0LE_1LA1RD_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G C [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1447_19 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LD1LE_0LF1RC_1LB0LG_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1447_20 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LB_0RC1LF_0LE0LG_0LA1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1447_21 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LF_1LG1LF_0LD0RB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1447_22 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE1RD_1LF0LF_1RE0LG_1LA1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1447_23 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RE_0LE0RC_1RD1LF_1LA1LG_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1447_24 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RD_0RG1LE_0LF0LE_0RA1LE_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LD_0LG1RE_0RF0RE_0LA1RE_0RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.
