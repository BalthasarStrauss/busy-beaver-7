(* BEC7_165.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 165) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_165_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RF_1RE1LG_1RA0RG_1LB0RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1LF_1LE1RG_1LA0LG_1RB0LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_165_01 : ~halts (TM_from_str "1RB---_0LC0LA_0LD1LC_1RE1LE_1RF1LG_1LC0RF_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_165_02 : ~halts (TM_from_str "1RB---_0LC0LB_1LD1LB_1RE---_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_165_03 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RE_1RF1RG_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_165_04 : ~halts (TM_from_str "1RB---_0LC0LD_1RF0RD_0LE1LE_1LB0LG_0RF1RA_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_165_05 : ~halts (TM_from_str "1RB---_0LC0LE_1RA0LD_1RE1LB_1RF1LG_0RC0RF_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_165_06 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1LC_1RE1LG_1RF0RB_0RA0RB_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_165_07 : ~halts (TM_from_str "1RB---_0LC0RF_1RE1RD_1RC0LD_0LF0LG_0RG1LD_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LE1LD_1LC0RD_0RF0RG_0LG1RD_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_165_08 : ~halts (TM_from_str "1RB---_0LC1LE_0RA1RD_1LB0LB_1RF0LE_0RG1RF_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0LA1LD_1RB0RB_1LF0RE_0LG1LF_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_165_09 : ~halts (TM_from_str "1RB---_0LC1LE_1RD1LC_0RE0RD_1LF1RE_1LA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_165_10 : ~halts (TM_from_str "1RB---_0LC1LG_1LC0LD_1RE1LD_1RF0RE_1LB0RF_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_165_11 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1LD_1RC0LE_0LC0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_165_12 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RB_1RE0LE_1LF1RA_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LB_1LE0RE_1RF1LA_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_165_13 : ~halts (TM_from_str "1RB---_0RC0RB_1LC1RD_0RA1RE_1LD0LF_1LG1LF_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_165_14 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_1LE---_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RG_1RE---_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_165_15 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RA_1LE1RD_0LF0LE_1LB0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LA_1RE1LD_0RF0RE_1RB0RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=10 *)
Lemma bec7_165_16 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0RF_1LE1RA_0RF0LE_1LD1RG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_0RD0LF_1RE1LA_0LF0RE_1RD1LG_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_165_17 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_1LE1LC_1LA0LF_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_165_18 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_1LE1RC_0RG0LF_1LE0LF_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_1RE1LC_0LG0RF_1RE0RF_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_165_19 : ~halts (TM_from_str "1RB---_1LC0LD_1LA1LB_1LC0LE_1RF0LE_0RF0RG_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_165_20 : ~halts (TM_from_str "1RB---_1LC0LD_1LC1LA_1RE1LD_1RF0RE_1LG0RF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_165_21 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF0RG_0LF1RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF0LG_0RF1LA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_165_22 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_1RF1RB_1RA0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_1LF1LB_1LA0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_165_23 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE1RB_1RB1RF_0RG1RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE1LB_1LB1LF_0LG1LA_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_165_24 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1LA1LE_1LE0LF_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
