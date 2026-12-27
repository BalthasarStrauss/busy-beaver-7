(* BEC7_075.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 75) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_075_00 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LC_0RF1RE_1RB1RA_1RF1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RC_0LF1LE_1LB1LA_1LF1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_075_01 : ~halts (TM_from_str "1RB---_0LC0RA_1LE1RD_1RC0LG_1LF0RE_0LF1LD_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1RE1LD_1LC0RG_1RF0LE_0RF1RD_0LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_075_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1RB0LE_1LG0LF_0RC1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_075_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1RD_1RC0LD_0LF1LB_1RA1LD_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LE1LD_1LC0RD_0RF1RB_1LA1RD_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_075_04 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RG_1LE1RD_0LF0LE_0RA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LG_1RE1LD_0RF0RE_0LA1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_075_05 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LC_0LB0RD_0LF0RG_1LC1LA_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_075_06 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RC_1RE0LE_1LA1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_075_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_075_08 : ~halts (TM_from_str "1RB---_0RC1RD_0LD1LD_1RE1RA_1LF0RB_1RB0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_0RD1RD_1LE1LA_1RF0LB_1LB0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_075_09 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_0LE0LD_0RA0LC_0RG0RA_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_0RE0RD_0LA0RC_0LG0LA_0LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_075_10 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_1LE1RC_0RG0LF_1LE0LF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_1RE1LC_0LG0RF_1RE0RF_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_075_11 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_1RE1RB_1LF1RE_0LG0LF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LB_1LE1LB_1RF1LE_0RG0RF_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_075_12 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_1LE0RD_0LE0LF_0LC1RB_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_1RE0LD_0RE0RF_0RC1LB_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_075_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RA1LE_1RF0LE_0RG0LF_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LA1RE_1LF0RE_0LG0RF_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_075_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LG_0RF0LE_1RF1RA_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RG_0LF0RE_1LF1LA_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_075_15 : ~halts (TM_from_str "1RB---_1LC0RG_0LG0RD_0RC0LE_1LF0LA_1RC0LE_1RF1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_075_16 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LC_0RD0RE_1LF1RE_0LG0LB_1RB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_075_17 : ~halts (TM_from_str "1RB---_1LC1LE_1RD1LB_0RE0RD_1LF0LC_0LG1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_075_18 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1LD_0LE1LG_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_075_19 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_0RE1RB_0RF1RF_0RG0RC_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_0LE1LB_0LF1LF_0LG0LC_0RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_075_20 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0RA1RF_1LE0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0LA1LF_1RE0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_075_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LB_1RA0RF_0LG1RG_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RB_1LA0LF_0RG1LG_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_075_22 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LC_0RF1LF_1RA0RG_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RC_0LF1RF_1LA0LG_1LF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_075_23 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_0RD0RF_1RG0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_0LD0LF_1LG0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_075_24 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_0LE1LE_0RA1LC_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
