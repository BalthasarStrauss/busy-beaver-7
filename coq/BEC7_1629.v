(* BEC7_1629.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1629) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1629_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LF_0LF0RG_1RD1LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RF_0RF0LG_1LD1RC_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1629_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1RE_1RA0RF_0LB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1LE_1LA0LF_0RB1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1629_02 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1629_03 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RD_1RA0LE_1LD0LF_1RA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LD_1LA0RE_1RD0RF_1LA1RE_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A F (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;1;0] [1;0;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1629_04 : ~halts (TM_from_str "1RB0RE_1RC1LB_1LD1LF_0LB1LA_0RE0RC_1RE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1629_05 : ~halts (TM_from_str "1RB0RF_0LB1LC_0LD---_0RE1RG_1RA1RF_1LD0RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1RC_0RD---_0LE1LG_1LA1LF_1RD0LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1629_06 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RE0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1629_07 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LG0LD_1LE0RF_1LA1LE_1LB0RA_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1629_08 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD---_1LB0RA_0LB0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD---_1RB0LA_0RB0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1629_09 : ~halts (TM_from_str "1RB0RF_1LB1RC_---1RD_1RE0RE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1LC_---1LD_1LE0LE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1629_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE1LD_1LC0LD_1RB1RE_1RG---_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE1RD_1RC0RD_1LB1LE_1LG---_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1629_11 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1RC_0LE0LD_1RF1RC_0RG---_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1LC_0RE0RD_1LF1LC_0LG---_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1629_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_1RE1RB_1LF---_1RA0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_1LE1LB_1RF---_1LA0LG_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1629_13 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0LG0RA_1LE1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0RG0LA_1RE1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1629_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LE1RG_1RE0LF_1RA1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RE1LG_1LE0RF_1LA1RC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1629_15 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE0RG_0RA1RE_1RA---_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE0LG_0LA1LE_1LA---_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1629_16 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LE1RD_---0RE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1RE1LD_---0LE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1629_17 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LC0RA_---1RG_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RC0LA_---1LG_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1629_18 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_1LA0RA_0RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1RA0LA_0LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1629_19 : ~halts (TM_from_str "1RB0RF_1LC1RF_---0LD_1LE1LF_1RF1LG_0LC0RA_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1629_20 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD1LA_1LE1RD_0RC0LE_1RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD1RA_1RE1LD_0LC0RE_1LG1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1629_21 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0RB_0RA0LE_0LD1LC_0RB1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD0LB_0LA0RE_0RD1RC_0LB1LD_0RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1629_22 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RB_0RE0LD_1LC1RE_0LE1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LB_0LE0RD_1RC1LE_0RE1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1629_23 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RB_0RE0LD_1LC1RE_1RG1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LB_0LE0RD_1RC1LE_1LG1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1629_24 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RC_1LE0LD_0RA1LC_1LA0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LC_1RE0RD_0LA1RC_1RA0LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.
