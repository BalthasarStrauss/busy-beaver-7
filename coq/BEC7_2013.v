(* BEC7_2013.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2013) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2013_00 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RB_1LD0RE_1LF1RE_1RG0LF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LB_1RD0LE_1RF1LE_1LG0RF_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2013_01 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RC_1RE0RG_1LF0RE_0LF0LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LC_1LE0LG_1RF0LE_0RF0RG_0RB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F G [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2013_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LF1LE_1RB1LE_0LA---_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2013_03 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD---_1RE1RD_1LF0RE_0LF0LG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD---_1LE1LD_1RF0LE_0RF0RG_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_2013_04 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB0RC_0LG0LE_1RF0LE_0RF0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2013_05 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_0LB0LE_1LF1RC_---0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2013_06 : ~halts (TM_from_str "1RB1RA_0RC0RA_0RD---_1LE0RD_0LE0LF_1LG1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LA_0LD---_1RE0LD_0RE0RF_1RG1LG_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2013_07 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_0LE0LD_0RF0LB_0RG0RA_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_0RE0RD_0LF0RB_0LG0LA_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2013_08 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0LE0LF_1RE0RA_---0LG_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0RE0RF_1LE0LA_---0RG_1LD1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2013_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LF0RA_0LD1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RF0LA_0RD1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2013_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RD1RF_1RG0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LD1LF_1LG0LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2013_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RF0RE_1RG1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LF0LE_1LG1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2013_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RG1RF_0LB---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LG1LF_0RB---_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2013_13 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA1LD_1LE0LG_0RF0LD_0RB0LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1LA1RD_1RE0RG_0LF0RD_0LB0RE_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2013_14 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RB1LD_0LB0LG_1RF0LE_0RF0RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2013_15 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_0RG1RF_0LB---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_0LG1LF_0RB---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2013_16 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1LG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1RG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2013_17 : ~halts (TM_from_str "1RB1RB_1RC0LG_1LD1RA_1LB0RE_1RD1RF_1RD---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RG_1RD1LA_1RB0LE_1LD1LF_1LD---_0RB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2013_18 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD1RC_1LE1RA_1LF0RD_1RC0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_0LD1LC_1RE1LA_1RF0LD_1LC0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_2013_19 : ~halts (TM_from_str "1RB1RC_0LC0RB_0RD1LD_0LE1LD_1RA0LF_---1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2013_20 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF---_0LA1RG_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF---_0RA1LG_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2013_21 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA1RD_1LE0RD_0LE0LC_1LG1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1LA1LD_1RE0LD_0RE0RC_1RG1LF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2013_22 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1RD_1LE0RD_0LE0LF_1RA1RD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_---1LD_1RE0LD_0RE0RF_1LA1LD_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2013_23 : ~halts (TM_from_str "1RB1RC_1LC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2013_24 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA1LD_1RA0RE_1LF1RE_0LC0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LA1RD_1LA0LE_1RF1LE_0RC0RF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
