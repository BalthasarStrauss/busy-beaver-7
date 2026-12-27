(* BEC7_867.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 867) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_867_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD---_1RE0RC_1RF1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD---_1LE0LC_1LF1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_867_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RA_1LE1LD_0LA---_1LA1LB_0RB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_867_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF1RF_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_867_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE0RB_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_867_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_0RB1LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_867_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1LD1LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_867_06 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LB1RG_1RE1RD_1LA0RD_0LA1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0RB1LG_1LE1LD_1RA0LD_0RA1RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=10 *)
Lemma bec7_867_07 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD0LA_1LE0RC_1LC---_0LB1LG_0LB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C D [0] [0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_867_08 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1LA_1RE1LD_0LC0RE_1LG0LB_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_867_09 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RC_0LE1RG_1LA---_0RC1LE_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_867_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1LE0RD_0LE0LA_1LA0RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD1LG_1RE0LD_0RE0RA_1RA0LB_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_867_11 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LB1RG_1RE1RD_1LA0RD_0LA1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0RB1LG_1LE1LD_1RA0LD_0RA1RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_867_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_0LE---_1LA0RB_0LA1LE_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LB_0RE---_1RA0LB_0RA1RE_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_867_13 : ~halts (TM_from_str "1RB0LG_0LC0RC_0LF1LD_1RE1LD_0RC0RE_1LC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_867_14 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB---_1LF1RG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_867_15 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LD---_0RE1RA_1RF0LB_1LA1RE_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_0RD---_0LE1LA_1LF0RB_1RA1LE_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_867_16 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LC_0LB0RD_0LF1RC_1LC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_867_17 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RF_1LE0RA_1RB0LE_0RD1RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LF_1RE0LA_1LB0RE_0LD1LA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_867_18 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_1LA1LF_1RA0RE_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_867_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_0LC---_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_867_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_0LF0RD_1LD0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_867_21 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_1RB0LF_1LE0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_867_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0LC_1LA1LF_0LA0LE_---0RD") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_867_23 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD1RG_1LE0RD_0LB1LE_---0LC_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_867_24 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LG_1RA1LE_0LB0RE_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
