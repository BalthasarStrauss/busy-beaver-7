(* BEC7_219.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 219) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_219_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_1LE1RD_1RF0LE_0LB1RF_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_1RE1LD_1LF0RE_0RB1LF_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_219_01 : ~halts (TM_from_str "1RB---_0LC1LG_1LD1LB_1LE0LB_0RE1RF_0LF0RA_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_219_02 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_0RD1LE_1RF0LE_0RF0RG_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_219_03 : ~halts (TM_from_str "1RB---_0LC1RE_1RD1RC_1LE0RC_0RG0LF_0LE1LD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LD1LC_1RE0LC_0LG0RF_0RE1RD_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_219_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LC1RD_0RA1RE_0LF0LF_1LG1LF_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_219_05 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE0LF_1RA0LF_0LE1LC_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LB_0RE0RF_1LA0RF_0RE1RC_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_219_06 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1LE_1LE0LG_1RF0LE_0RF1RC_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_219_07 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_0LA1LE_1RF0LE_0RF0RD_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_219_08 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC0RA_1LB1RF_1RC0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC0LA_1RB1LF_1LC0RE_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_219_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RC1LE_0RE0RD_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LC1RE_0LE0LD_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_219_10 : ~halts (TM_from_str "1RB---_1LC1LB_0LF1LD_1LE1RD_1LA0LB_1RG0LC_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_219_11 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RA_1RD0RF_1LG1RF_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LA_1LD0LF_1RG1LF_1LD0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_219_12 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_0RF1RG_1LD1RF_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_219_13 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0RF0RF_1LF1RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0LF0LF_1RF1LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_219_14 : ~halts (TM_from_str "1RB---_1LC1RF_1LA0LD_1RE1LD_0LF0RE_0RD1LG_0LC1RC") c0.
Proof. solve_bec7_vm 1000%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_219_15 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LA1RB_0LB1LF_1LB0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LD_1RA1LB_0RB1RF_1RB0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_219_16 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RE_1RD0LE_0RC0LF_1RA0RB_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_219_17 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RB_1LE0RD_0LE0LF_0RA0LG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LB_1RE0LD_0RE0RF_0LA0RG_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_219_18 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_0RC1RE_1LF1RE_0LD0LF_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_0LC1LE_1RF1LE_0RD0RF_0LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_219_19 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RA_0LF1RB_1RF0RF_1LG1RE_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LA_0RF1LB_1LF0LF_1RG1LE_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_219_20 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_0LD0LE_1RA1RC_1LE1RF_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_0RD0RE_1LA1LC_1RE1LF_0LC1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_219_21 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RB_0LE1LB_1LB1LF_1RC0LF_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LB_0RE1RB_1RB1RF_1LC0RF_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_219_22 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0LC_1RB0LG_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_219_23 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0RD_0LF1LD_1LF0LG_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_219_24 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RC_1LE1RG_0LA0LF_1LG1LB_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LC_1RE1LG_0RA0RF_1RG1RB_1LC0RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;1;1] [1] 5000%N. Qed.
