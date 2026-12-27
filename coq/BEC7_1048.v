(* BEC7_1048.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1048) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1048_00 : ~halts (TM_from_str "1RB0RF_0LC---_1LE1LD_1LE1RG_1RA0LC_0RA1RE_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1048_01 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LG0LD_1LE0RF_1LA1LE_1LB0RA_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1048_02 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LE1LA_0RE---_1LC1RE_1LG1RF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LD_1RE1RA_0LE---_1RC1LE_1RG1LF_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1048_03 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1LG_1LE0LB_1LF0LD_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1048_04 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD0RE_1LB---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RD_1RD0LE_1RB---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1048_05 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE0LC_1LB---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE0RC_1RB---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1048_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1LC_1LE0LB_1RA0LD_0RA1RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1048_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RF1LD_1LE1RG_0LB0LE_---1RA_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LF1RD_1RE1LG_0RB0RE_---1LA_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1048_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LB_1LE1RD_0RA0LE_0LG1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RB_1RE1LD_0LA0RE_0RG1LF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1048_09 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LG0LD_1RE0LC_1LB0RA_0RE1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_0RG0RD_1LE0RC_1RB0LA_0LE1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1048_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RF_0RA1RE_1RA1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LF_0LA1LE_1LA1RG_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1048_11 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LC0LD_1LE0LC_1RA0RG_1RE---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RC0RD_1RE0RC_1LA0LG_1LE---_0LE0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1048_12 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD1RC_1LE0LD_0RF0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD1LC_1RE0RD_0LF0RD_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1048_13 : ~halts (TM_from_str "1RB0RF_1RC1LF_0RD0LC_1LE1RA_1LC1RE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RF_0LD0RC_1RE1LA_1RC1LE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1048_14 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LB0RD_1LE1RD_---0RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LD_1RB0LD_1RE1LD_---0LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1048_15 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1RB_1RC0LE_0RA0LD_1RG1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1LB_1LC0RE_0LA0RD_1LG1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1048_16 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1RC_0RE0LD_1LC1RA_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1LC_0LE0RD_1RC1LA_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1048_17 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RE_1LB0RG_0LB1RF_0RA---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LE_1RB0LG_0RB1LF_0LA---_1LD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1048_18 : ~halts (TM_from_str "1RB0RG_0RC0RC_1RD0LD_1LC0LE_1LF0LF_1RA1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1048_19 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RF_1LE0RE_1RB0LE_1LF0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD1LF_1RE0LE_1LB0RE_1RF0RG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1048_20 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD1RD_0RE1RC_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1048_21 : ~halts (TM_from_str "1RB0RG_1LC---_0RE1LD_1LC0LD_1RF1RE_1LC0RA_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LE1RD_1RC0RD_1LF1LE_1RC0LA_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1048_22 : ~halts (TM_from_str "1RB0RG_1LC0LA_1LD1RC_0RE0LD_0LC1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_1RD1LC_0LE0RD_0RC1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1048_23 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RE0LD_0LC1LD_0RE1RF_1RA0LB_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1048_24 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RD0LC_1LB1RE_1RA1RF_0RA0RD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_0LD0RC_1RB1LE_1LA1LF_0LA0LD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
