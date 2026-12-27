(* BEC7_1093.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1093) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1093_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1093_01 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD1RC_1LE0RD_0LE0LA_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD1LC_1RE0LD_0RE0RA_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_1093_02 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RC_1RE1RD_1LA1RC_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0LC_1LE1LD_1RA1LC_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F G [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1093_03 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD1LC_0RE0RD_0LF1LC_1LE0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1093_04 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB---_1LA0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_1RB---_1RA0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1093_05 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LC1RD_1LA0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_1RC1LD_1RA0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1093_06 : ~halts (TM_from_str "1RB1LG_0LC0RB_0LF1LD_1RE1LD_0RC0RE_1LC1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1093_07 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RA1LD_1LE0LA_1RF1LD_1LB0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1093_08 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RC_1LE0RD_0LE1LF_1RG1RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LC_1RE0LD_0RE1RF_1LG1LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1093_09 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LC_0RE0RD_1LA0LA_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1093_10 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_1LD0LE_1RF1LE_1RB0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1093_11 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RD0LC_0LE0RF_0RF1LC_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_1LD0RC_0RE0LF_0LF1RC_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1093_12 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LA0RF_1RF0RE_1LA1RB_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_---0RD_1RA0LF_1LF0LE_1RA1LB_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1093_13 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD1RE_1LB1LD_1RF0RF_0LA0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1093_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD---_0RE0RB_0LF0LC_0LA1RF_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1093_15 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0RB_0LD0LE_1LA1LE_1RG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LF_1RD0LB_0RD0RE_1RA1RE_1LG0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1093_16 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1093_17 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RA0LD_0LC1LB_0RG1RF_0RA---_1RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_1LA0RD_0RC1RB_0LG1LF_0LA---_1LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_1093_18 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LB_1LF0LC_0LG0RC_1LA---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D A (@nil Sym) (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_1093_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA1LD_1LE0LF_1LC---_0LD1LG_1LD1LC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G A (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1093_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1LD0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1RD0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1093_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_0LE0RD_1LB0LD_1LD1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_0RE0LD_1RB0RD_1RD1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1093_22 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LA1RF_1LF1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RA1LF_1RF1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1093_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LF1RG_---1RA_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RF1LG_---1LA_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1093_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RB1RF_0RE0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LB1LF_0LE0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
