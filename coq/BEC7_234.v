(* BEC7_234.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 234) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_234_00 : ~halts (TM_from_str "1RB---_0LC0RG_0LD0LC_1RE1LF_1RC0RB_1LD0LF_0RA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_234_01 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0LC_1RE1LF_0RB1RC_0LD0LF_0RB0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_234_02 : ~halts (TM_from_str "1RB---_0LC1LG_0LD1LC_1RE1LB_1RF0LA_1LC0RF_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_234_03 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RA_1LE0LF_1LF1RE_1LG0LF_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0LD0LA_1RE0RF_1RF1LE_1RG0RF_1LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_234_04 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_0RE1LD_1RF0RC_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_0LE1RD_1LF0LC_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_234_05 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RA_0LE0LF_0RF1LD_0LG1LF_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_234_06 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1LF_1LE0LG_0RE1RC_1RE0LF_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_234_07 : ~halts (TM_from_str "1RB---_0RC1RA_1LC0LD_0LE0LG_1RF1LG_1RB0RF_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_234_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RB0LE_0RD1RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LB0RE_0LD1LG_1LB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_234_09 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1RA_1LE0RG_0LE0LF_1RA1RD_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_0LD1LA_1RE0LG_0RE0RF_1LA1LD_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_234_10 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LF_0LE0LD_0RA0LC_0RG0LG_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RF_0RE0RD_0LA0RC_0LG0RG_0LD1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_234_11 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RB_1LE1RC_0RF0LE_0LG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LB_1RE1LC_0LF0RE_0RG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_234_12 : ~halts (TM_from_str "1RB---_1LB1RC_0RA1LD_0LE0RC_0RF1LE_1RG0LD_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LA1RD_0RE0LC_0LF1RE_1LG0RD_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_234_13 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1RD_1LB1RD_0RF1RC_1RG1RE_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LE1LD_1RB1LD_0LF1LC_1LG1LE_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_234_14 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RG_1RF1LE_0RG0RF_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_234_15 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_1RF0RE_1RC0RE_1LC0LF_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_234_16 : ~halts (TM_from_str "1RB---_1LC0RA_0RD1LD_0RE0LD_0LG1RF_0RB1LG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LD1RD_0LE0RD_0RG1LF_0LB1RG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_234_17 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_1LE1RD_0RF0LE_0LD1RG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_1RE1LD_0LF0RE_0RD1LG_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_234_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA1LE_1LF1LF_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_234_19 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LC_1LG1LE_1RF0LE_0RF1RD_0RF0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_234_20 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0LD_1RD1RB_0RB1RF_0RA1LG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RC0RD_1LD1LB_0LB1LF_0LA1RG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_234_21 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC0RA_1LB1RF_1RC0LE_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC0LA_1RB1LF_1LC0RE_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_234_22 : ~halts (TM_from_str "1RB---_1LC1LD_1LE1LA_1LB0LD_1RF1LE_1RG0RF_1LC1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_234_23 : ~halts (TM_from_str "1RB---_1LC1LD_1LF1LD_1RE0LD_0RE0RC_0LG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_234_24 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LF0RE_0RD0LB_1RC1RA_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
