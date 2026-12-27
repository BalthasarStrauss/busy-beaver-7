(* BEC7_1442.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1442) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1442_00 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LC_0RE0LG_1LF---_1RA0RA_0LE0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1442_01 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LC_0RE0LG_1LF---_1RA0RA_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1442_02 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LC_1RA0LE_0LG1LF_1RA0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1442_03 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0RC_0LD1LE_1RA1LE_---1RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD0LC_0RD1RE_1LA1RE_---1LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1442_04 : ~halts (TM_from_str "1RB1RC_0LB0LC_1RD1RF_1RE---_1RA1RF_1LB0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RB0RC_1LD1LF_1LE---_1LA1LF_1RB0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1442_05 : ~halts (TM_from_str "1RB1RC_0LC1LG_0RD0LB_1RE0RA_1RF0LC_1LC0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RG_0LD0RB_1LE0LA_1LF0RC_1RC0LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1442_06 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RC_---1RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LC_---1LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1442_07 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LE1RD_1RC---_0RG0LF_0LC0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_1RE1LD_1LC---_0LG0RF_0RC0RE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1442_08 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RA1RD_0RG0LE_0RC1LF_0LE0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LD_1LA1LD_0LG0RE_0LC1RF_0RE0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1442_09 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1RE0RF_0LD---_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_1LE0LF_0RD---_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1442_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1RC_0RE0LD_0LC1RF_0RB1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1LC_0LE0RD_0RC1LF_0LB1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1442_11 : ~halts (TM_from_str "1RB1RD_1LC0RB_1RD1LC_0LE0RD_1LF1LG_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1442_12 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_---1RB_1RF0LE_0RF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1442_13 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_1LE0RG_0LE1LC_0RE0RG_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0RA1RF_1RE0LG_0RE1RC_0LE0LG_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1442_14 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RC_0LE1RA_0LG1LF_1LD1RG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1442_15 : ~halts (TM_from_str "1RB1RD_1RC0LA_1RD0LE_1LB0RG_1LC1LF_---1LC_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1442_16 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RG_---1RE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1442_17 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA0RB_1LE0RG_0RA0LF_0LE1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LC_0RA0LB_1RE0LG_0LA0RF_0RE1RD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1442_18 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_0LD1RE_1LF0LE_1LB0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1442_19 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LB0LF_1RE1LD_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1442_20 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LG_1LB0LF_0LD1LD_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1442_21 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD0RE_1LB---_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RB_0LD0LE_1RB---_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1442_22 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_---1RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_---1LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1442_23 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_0LA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_0RA1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1442_24 : ~halts (TM_from_str "1RB1RD_1RC1RF_0RD1LD_1LE0RD_0LE1LA_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0LD1RD_1RE0LD_0RE1RA_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
