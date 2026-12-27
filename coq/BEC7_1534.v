(* BEC7_1534.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1534) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1534_00 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_1LF0LE_1LG1LC_1RA1LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1534_01 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LE1LG_1RF1RE_1LD0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RE1RG_1LF1LE_1RD0LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1534_02 : ~halts (TM_from_str "1RB0RB_1RC---_1RD1RA_0RE1RD_1LF0RD_0LG0LA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1LD1LA_0LE1LD_1RF0LD_0RG0RA_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1534_03 : ~halts (TM_from_str "1RB0RB_1RC1LD_1RD0LF_1LA0RE_0RD0LA_1LC1LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1534_04 : ~halts (TM_from_str "1RB0RC_1LC0LD_0RE0LD_0LB1RC_1RG1RF_0RG---_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RD_0LE0RD_0RB1LC_1LG1LF_0LG---_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1534_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LD1RC_0RB0LD_0LG0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_1RD1LC_0LB0RD_0RG0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1534_06 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD0RC_1LE1LB_0LA0LF_1LG0LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1534_07 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LG1LE_---1LF_0LD0LA_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1534_08 : ~halts (TM_from_str "1RB0RD_0RC0RE_0RD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LE_0LD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1534_09 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1534_10 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD1RG_1LE1RD_1LA0LE_0LA1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD1LG_1RE1LD_1RA0RE_0RA1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1534_11 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD---_1LE1RG_1RF0LE_1LB0RA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD---_1RE1LG_1LF0RE_1RB0LA_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1534_12 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_0RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1534_13 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LD1RE_1RB0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1534_14 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_---1LE_1RC0LE_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_---1RE_1LC0RE_0LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1534_15 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LA1LC_1LC0RD_1RC0LF_1LG0LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1534_16 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RG_0RE1LA_1LF1RE_1LA0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LG_0LE1RA_1RF1LE_1RA0RF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1534_17 : ~halts (TM_from_str "1RB0RE_1LC0LD_0RA1LD_0LB---_1RE1LF_1LD1RG_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0LA1RD_0RB---_1LE1RF_1RD1LG_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1534_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0LC1LB_1LF0RG_1RG---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_0RC1RB_1RF0LG_1LG---_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1534_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LE_0RF1RG_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RE_0LF1LG_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1534_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1LE_0RF1RA_1LA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1RE_0LF1LA_1RA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1534_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LG_1RA1RF_0RA---_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RG_1LA1LF_0LA---_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1534_22 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_1LA0RG_1LF1RE_0LA0LF_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_1RA0LG_1RF1LE_0RA0RF_0RC1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1534_23 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD1RF_0RB1LE_1LD0LE_---0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD1LF_0LB1RE_1RD0RE_---0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1534_24 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RE0RG_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
