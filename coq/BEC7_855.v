(* BEC7_855.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 855) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_855_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1RC1LF_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_855_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RC_1LF---_0LG1RA_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_855_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RD_1RC0LE_1LE0RF_1RA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_855_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RF_1RF1LE_0LG0LC_---1LA_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_855_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RG_1LA1LE_0LF0LF_1LC0LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_855_05 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1RC_1LE1RD_0LA0LE_0RG1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD1LC_1RE1LD_0RA0RE_0LG1LC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_855_06 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0LF_0LE0LD_1RE0RB_1RG1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0RF_0RE0RD_1LE0LB_1LG1LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_855_07 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD1LA_0LE---_1LF0RE_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD1RA_0RE---_1RF0LE_0RF0RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_855_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1LF0LG_1LD---_0RE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_855_09 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LB---_1RE0RG_1LF0RE_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RB---_1LE0LG_1RF0LE_0RF0RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_855_10 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC1LA_---0RE_1LE1RF_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC1RA_---0LE_1RE1LF_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_855_11 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RB_1RF0LE_0LD1LC_---1RA_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0LB_1LF0RE_0RD1RC_---1LA_0RA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_855_12 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0RE1LF_---0LF_1RG0LE_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_855_13 : ~halts (TM_from_str "1RB1LC_0LC0RB_0RD1LD_0LE1LD_1RA0LF_---1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=10 *)
Lemma bec7_855_14 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LB1RD_0RE0LF_0LA---_0RG0RF_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RB1LD_0LE0RF_0RA---_0LG0LF_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C A [0;0] [1;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_855_15 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD0LG_1RE1LD_0RE1RB_1RE0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_855_16 : ~halts (TM_from_str "1RB1LC_1LC0RC_1LD1LA_1LE---_1RF0LC_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_855_17 : ~halts (TM_from_str "1RB1LC_1LC1LG_1RD0LB_1RE1LD_0LF0RE_0RD0LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_855_18 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LD0LC_0RE0LE_0RF1RE_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_1RD0RC_0LE0RE_0LF1LE_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_855_19 : ~halts (TM_from_str "1RB1LC_1LC1RG_---0LD_0LE1LD_1RF1LE_0RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_855_20 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RA_1LF1RE_1RD0RE_0LG0LF_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LA_1RF1LE_1LD0LE_0RG0RF_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_855_21 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA1LE_0LG1LF_1RB1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_855_22 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LC0LD_0RE0LG_1RF0RD_1RB1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RC0RD_0LE0RG_1LF0LD_1LB1LD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_855_23 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RC1LA_0LG1LE_0LF1LF_1RC0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_855_24 : ~halts (TM_from_str "1RB1LD_1LC1RC_---1RA_1RE1RD_1LF0RD_1RB0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_---1LA_1LE1LD_1RF0LD_1LB0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
