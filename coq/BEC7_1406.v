(* BEC7_1406.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1406) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1406_00 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LC_1LE0RD_1RF0LC_0LG0RB_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1406_01 : ~halts (TM_from_str "1RB---_0LC1LE_0LD1LB_1RA1LC_1RE0LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1406_02 : ~halts (TM_from_str "1RB---_0LC1LE_1LA1LD_0LC0LD_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1406_03 : ~halts (TM_from_str "1RB---_0LC1LF_0LE1LD_0LC0RE_1RA1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1406_04 : ~halts (TM_from_str "1RB---_0LC1RA_1RB1RD_1LE0RD_0LE1LF_1RF1RG_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LB1LD_1RE0LD_0RE1RF_1LF1LG_0LC1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1406_05 : ~halts (TM_from_str "1RB---_0LC1RG_1LF0RD_1RE0RA_0RB1RD_1RE0LF_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RF0LD_1LE0LA_0LB1LD_1LE0RF_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1406_06 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RC_1LF0LE_0RG0LE_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LC_1RF0RE_0LG0RE_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1406_07 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LE_0RE1RD_0RF1RD_1LA1RA_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RE_0LE1LD_0LF1LD_1RA1LA_0RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1406_08 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RC_0LE0LD_1RF0RC_0RG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LC_0RE0RD_1LF0LC_0LG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1406_09 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RB_1LE1RD_1LB0LE_0RG0LD_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1LD1LB_1RE1LD_1RB0RE_0LG0RD_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1406_10 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RB_1LE0LG_0LG1LF_0LE1RG_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1406_11 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0RF_0RF1RF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1406_12 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LF0RA_1LG1RD_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RF0LA_1RG1LD_0LF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1406_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_0RG1RF_1RB1RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_0LG1LF_1LB1LA_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1406_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE1RB_0RG0RF_0LD1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE1LB_0LG0LF_0RD1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1406_15 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0RD_1RG0LE_1LF1LD_1LA0LD_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1406_16 : ~halts (TM_from_str "1RB---_1LC1LC_0LG0RD_0RC0LE_1LF0LA_1RC0LE_1RF1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1406_17 : ~halts (TM_from_str "1RB---_1LC1RA_0RE1LD_1RE0RF_1RB1RC_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE1RD_1LE0LF_1LB1LC_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1406_18 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0RC_1RE0RF_1LD1RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0LC_1LE0LF_1RD1LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1406_19 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0RG_1RE0RF_1LD1RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0LG_1LE0LF_1RD1LF_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1406_20 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_1RC1RD_0RG0LB_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_1LC1LD_0LG0RB_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1406_21 : ~halts (TM_from_str "1RB---_1LC1RD_0LE0RD_0RA1LC_0RF1LE_1RG0LC_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RE0LD_0LA1RC_0LF1RE_1LG0RC_1LC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1406_22 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE0LD_1LB0RD_1RB0RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_1RE0RD_1RB0LD_1LB0LG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1406_23 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1LF0LE_1LC0RF_1RB1LF_0LE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1406_24 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_0RE1RD_1LF0RD_0LG0LA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_0LE1LD_1RF0LD_0RG0RA_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
