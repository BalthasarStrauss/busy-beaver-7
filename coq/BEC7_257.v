(* BEC7_257.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 257) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_257_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_1LC0RF_1RG1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_1RC0LF_1LG1LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_257_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LC_1RF1LF_1RA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LF1RF_1LA0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_257_02 : ~halts (TM_from_str "1RB0RF_0LC1LF_1LE0LD_1LB1LG_1RF1LC_1RA0RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_257_03 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LD_1LA0LA_0RE0RA_0LC1RG_---1RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_257_04 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1LC_1LE1LG_1RA0LD_0RA1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_257_05 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1LG_1LE0LB_1RA0LD_0RA1RE_1LC---") c0.
Proof. solve_bec7_vm 1000%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_257_06 : ~halts (TM_from_str "1RB0RF_0RC1RA_0RD1RA_1LE0RD_0LE1LF_1RB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0LD1LA_1RE0LD_0RE1RF_1LB0LG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_257_07 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RD_1LE1RA_1RB0LE_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LD_1RE1LA_1LB0RE_0LA0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_257_08 : ~halts (TM_from_str "1RB0RF_1LC0LG_---1RD_1RF0LE_0LD1LE_1RA0RA_0RE1LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_257_09 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1RC_0RE0LD_0LB1RA_0RA0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD1LC_0LE0RD_0RB1LA_0LA0LC_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_257_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC0LG_1RC1LB_1RA0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0RC0RG_1LC1RB_1LA0LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_257_11 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1RB_1RA1RF_1LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1LB_1LA1LF_1RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_257_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LB0LC_1RF---_1LG0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RB0RC_1LF---_1RG0LG_1RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_257_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE0LA_1RE1RF_0LF1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0RA_1LE1LF_0RF1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_257_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RG_1RA1RF_0LD---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LG_1LA1LF_0RD---_0LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_257_15 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0RB_0RA0LE_0LD1LC_1RG1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0LB_0LA0RE_0RD1RC_1LG1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_257_16 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LD1RC_1LE0LD_0RE1RF_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LC_1RD1LC_1RE0RD_0LE1LF_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_257_17 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LC1LA_0RE1RF_1RF---_1LC1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_0RC1RA_0LE1LF_1LF---_1RC1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=01 *)
Lemma bec7_257_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE0LD_1RF1LC_1LB1RE_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE0RD_1LF1RC_1RB1LE_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D E [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_257_19 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_0RF---_0RA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_0LF---_0LA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_257_20 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0LE0RC_0RF1LD_1RA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0RE0LC_0LF1RD_1LA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_257_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0RF_1RA1RF_0RA0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0LF_1LA1LF_0LA0RA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_257_22 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_1LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_257_23 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RA1LD_1LE0LD_0RB1LF_---1LA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LA1RD_1RE0RD_0LB1RF_---1RA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_257_24 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
