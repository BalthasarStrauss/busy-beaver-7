(* BEC7_1730.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1730) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1730_00 : ~halts (TM_from_str "1RB---_1LC0LF_1LD1RC_1RE0LE_1LA1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1730_01 : ~halts (TM_from_str "1RB---_1LC0LG_0LC1LD_1RD1RE_0RA1LF_1LC0RF_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RC1RD_1LD1LE_0LA1RF_1RC0LF_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1730_02 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0LD_0LB0RF_1RD1LC_1RE0RF_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1730_03 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_1LE1RD_1LF0LE_0RF1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_1RE1LD_1RF0RE_0LF1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1730_04 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LC1RF_1LE0RG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RC1LF_1RE0LG_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1730_05 : ~halts (TM_from_str "1RB---_1LC0RC_1RA1LD_0RD0LE_1RA1LF_1RG1LF_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1730_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1RC_0RE0LD_1RF1LE_0LB1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD1LC_0LE0RD_1LF1RE_0RB1LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1730_07 : ~halts (TM_from_str "1RB---_1LC0RG_0LC0LD_1RE0LF_1RD1RF_0RA1RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC0RD_1LE0RF_1LD1LF_0LA1LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1730_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC1RD_0RB0LF_0LE1LC_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC1LD_0LB0RF_0RE1RC_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1730_09 : ~halts (TM_from_str "1RB---_1LC1LE_0RF1LD_1LA0LE_1LB0LE_1LC1RG_1RF0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat B G F [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1730_10 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD1RE_0LG1LF_1LC0RF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0RG1RF_1RC0LF_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1730_11 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RD0RE_0LF1RG_0RB0RA_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LD0LE_0RF1LG_0LB0LA_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1730_12 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_1RF0RA_1RE0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_1LF0LA_1LE0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1730_13 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_0LE1RF_1LB1RA_1RE0RG_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_0RE1LF_1RB1LA_1LE0LG_0LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1730_14 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_1RA1RD_0RG0LB_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_1LA1LD_0LG0RB_0RC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1730_15 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LB_1LE0LF_0RB0RE_0LG1LG_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1730_16 : ~halts (TM_from_str "1RB---_1LC1RF_0LC1LD_1LE0RG_1RE0RF_0RA0RD_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RC1RD_1RE0LG_1LE0LF_0LA0LD_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1730_17 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1LE0RD_0LE0LF_0RA1LG_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1RE0LD_0RE0RF_0LA1RG_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1730_18 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RG_0LF0LE_1LD1RF_0LG1LF_1RA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1730_19 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LE0LD_0LF1LD_1LA0RG_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1RE0RD_0RF1RD_1RA0LG_0LG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1730_20 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LC_0LB0RD_1LF1LF_1LG1RG_0LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1730_21 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_0RE1RD_1LF1RB_1LG1RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RG_0LE1LD_1RF1LB_1RG1LA_0RD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1730_22 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE1RC_1RD0LF_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE1LC_1LD0RF_0LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1730_23 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE1RE_1RD0LF_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE1LE_1LD0RF_0LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1730_24 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_0LF0LE_1LG0LF_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.
