(* BEC7_1228.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1228) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1228_00 : ~halts (TM_from_str "1RB1RE_1RC0LF_0LD0LC_1RA1LD_---0RF_0RG1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_0RD0RC_1LA1RD_---0LF_0LG1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1228_01 : ~halts (TM_from_str "1RB1RE_1RC0RB_0LC1LD_0LF0LA_1RB1LE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1228_02 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0LB_1LA---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0RB_1RA---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1228_03 : ~halts (TM_from_str "1RB1RF_0LC0LD_0LD1LD_1LE1LB_1LF1LG_1RA0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1228_04 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LD1LB_0LE1LG_1RF0LE_0RF0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1228_05 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RA1LB_0RB0LE_1LE1RA_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1228_06 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RA0RD_1LE1RD_1LC0LE_0RB1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LA0LD_1RE1LD_1RC0RE_0LB1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1228_07 : ~halts (TM_from_str "1RB1RF_0LC1RD_0LC1LA_0RE1RG_0LA1RE_1LC0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LD_0RC1RA_0LE1LG_0RA1LE_1RC0LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1228_08 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RA1LB_0RA0LE_---0LF_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1228_09 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RA1LB_0RA0LE_---1LF_1RG0LF_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1228_10 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD0RA_1LE---_0LE0LF_1RB0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LB_1RD0LA_1RE---_0RE0RF_1LB0LG_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1228_11 : ~halts (TM_from_str "1RB1RF_1LC---_1RA0RD_1LE1RD_1LC0LE_0RG0RD_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA0LD_1RE1LD_1RC0RE_0LG0LD_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1228_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_---0LD_0LE0LA_1LF0RC_1RB1LE_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1228_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1RD1LE_1LF0LF_0RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_1LD1RE_1RF0RF_0LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1228_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0RD_1RE0LD_0RB1RE_1LE0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0LD_1LE0RD_0LB1LE_1RE0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1228_15 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RD1RE_0RA0LB_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LD1LE_0LA0RB_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1228_16 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LC_0LE0RF_0RC1LD_0RA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1LD0RC_0RE0LF_0LC1RD_0LA1RG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1228_17 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RC_1LE0LD_0RA0RG_0RA---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD1LC_1RE0RD_0LA0LG_0LA---_1LA1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1228_18 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RC_1LE0LD_0RF0LD_1RA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LC_1RE0RD_0LF0RD_1LA1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1228_19 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1228_20 : ~halts (TM_from_str "1RB1RF_1RC1LF_0LD0RC_0RB1LE_0LA0RD_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1228_21 : ~halts (TM_from_str "1RB1RF_1RC1LF_0RD1RE_0RE---_1LB0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RF_0LD1LE_0LE---_1RB0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1228_22 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RD_0RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RB0LD_0LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1228_23 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD1RC_1LE0LD_0RA0RG_0RA0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD1LC_1RE0RD_0LA0LG_0LA0LE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1228_24 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RB_1RA0LE_0LD1LC_---0RE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LB_1LA0RE_0RD1RC_---0LE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
