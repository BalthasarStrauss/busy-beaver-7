(* BEC7_1738.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1738) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1738_00 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LG0LE_0RC1LF_1LD---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1738_01 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD0RF_---1LE_1RC0LE_0RG1RA_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD0LF_---1RE_1LC0RE_0LG1LA_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1738_02 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD1LC_1RA0LE_1RG0RF_0LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LE_1LD1RC_1LA0RE_1LG0LF_0RB0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1738_03 : ~halts (TM_from_str "1RB0RD_0RC0LD_0RD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_0LD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1738_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LA1RC_1LE1RD_1LA0LE_0RC1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_0RA1LC_1RE1LD_1RA0RE_0LC1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1738_05 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE---_1LF1RF_1LA0LG_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1738_06 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LF_1LA0LG_1LD0LD_---1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1738_07 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LE_0LF---_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1738_08 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LA0RG_1LE1RD_1LF0LE_---0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RB_1RA0LG_1RE1LD_1RF0RE_---0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1738_09 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LA0RC_1RE---_1LF0LG_1LB1LD_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1738_10 : ~halts (TM_from_str "1RB0RE_0LB0LC_1RD1LC_1RE1RA_1RF1RG_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1LD1RC_1LE1LA_1LF1LG_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1738_11 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0RF_1RA0RA_0LB0LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1738_12 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD0RG_0RA0LD_1LF---_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB0RC_1RD0LG_0LA0RD_1RF---_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1738_13 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LA_1RA1LE_---1LF_1LC0LG_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1738_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_1RG0RF_0LE---_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_1LG0LF_0RE---_0LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1738_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LD0LC_0RE0LB_1RF0RC_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0RD0RC_0LE0RB_1LF0LC_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1738_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LF_0LF1RG_1RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RF_0RF1LG_1LD1RC_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1738_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0RG_1RA1RF_0RA---_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0LG_1LA1LF_0LA---_0RC1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1738_18 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RD1LB_---0RE_0LF0RA_1LF0LG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat B E A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=010 *)
Lemma bec7_1738_19 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RA_0LE1RE_0RA1LF_0LG0LF_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LA_0RE1LE_0LA1RF_0RG0RF_0LD1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B F F [1] [0] [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1738_20 : ~halts (TM_from_str "1RB0RE_1RC1RD_1RD0RB_1RE1RB_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1LD0LB_1LE1LB_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1738_21 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD---_0LA1RD_1LF1RE_1LA0LF_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD---_0RA1LD_1RF1LE_1RA0RF_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1738_22 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF1LD_1LE---_1LC0LB_1LG0RB_1RB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1738_23 : ~halts (TM_from_str "1RB0RF_0LC1LD_0LD1LC_1RE0LB_1RF1LC_1LG0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1738_24 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0LC_1LE0LG_1RA1LD_1RE0RA_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
