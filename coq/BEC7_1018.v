(* BEC7_1018.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1018) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1018_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RF_1RE1RF_1RA0RG_1LB0RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1LF_1LE1LF_1LA0LG_1RB0LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1018_01 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LC_0RE0RD_1LE0LF_0RB1LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1018_02 : ~halts (TM_from_str "1RB---_0LC1RA_1RA1LD_0LC0RE_1LE1RF_1LG0RF_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LA1RD_0RC0LE_1RE1LF_1RG0LF_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1018_03 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_0RD0LE_1RF1LE_0RG0RF_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1018_04 : ~halts (TM_from_str "1RB---_0LC1RD_1RE1RD_1RE1RA_1LF0RC_1RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1LE1LD_1LE1LA_1RF0LC_1LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1018_05 : ~halts (TM_from_str "1RB---_0LC1RD_1RF0LD_1RA1RE_1LF0RG_0LF1LC_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1LF0RD_1LA1LE_1RF0LG_0RF1RC_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1018_06 : ~halts (TM_from_str "1RB---_0LC1RG_1LD0RC_0LE0LD_1LF0LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1018_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RC_1RF1LF_0RB0LD_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LC_1LF1RF_0LB0RD_0LA0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1018_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LC1RD_0RA1RE_1LD0LF_0LD1LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1018_09 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0RB_1LE1RC_0RF0LE_0LD1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1LD0LB_1RE1LC_0LF0RE_0RD1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1018_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RD_1LE1RG_0RF0LE_0LB1RB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LD_1RE1LG_0LF0RE_0RB1LB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=11 *)
Lemma bec7_1018_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RD_1LE1RG_0RF0LE_0LB1RF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LD_1RE1LG_0LF0RE_0RB1LF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1018_12 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RF_0LD0LE_1RA1RC_0RC1RF_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LF_0RD0RE_1LA1LC_0LC1LF_0LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1018_13 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_1LE1RC_0RF0LE_0LG1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LB_1RE1LC_0LF0RE_0RG1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1018_14 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1018_15 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1LC0LG_1RD0RF_1RC0RE_0RA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1018_16 : ~halts (TM_from_str "1RB---_1LC0LD_0LF1LD_0LE0RF_1LC0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1018_17 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_1LE1RD_0RF0LE_0LD1RC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_1RE1LD_0LF0RE_0RD1LC_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1018_18 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_1LE1RD_0RF0LE_0LD1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_1RE1LD_0LF0RE_0RD1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1018_19 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_0RC1RF_1RA0RG_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_0LC1LF_1LA0LG_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1018_20 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RB1RF_0RA0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LB1LF_0LA0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1018_21 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1LA1LE_1LE1LF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1018_22 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1RC_1LE1RC_0RG0LF_0LD0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD1LC_1RE1LC_0LG0RF_0RD0RE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1018_23 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LE0RC_0RF0LD_1LB0RB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RE0LC_0LF0RD_1RB0LB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1018_24 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0LE0RA_1LC0LD_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
