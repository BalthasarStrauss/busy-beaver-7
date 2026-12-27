(* BEC7_1959.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1959) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1959_00 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1LD_0LE0LD_0RF1RB_1RA1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_0LG1RD_0RE0RD_0LF1LB_1LA1LC_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1959_01 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_1LD0RF_1RG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_1RD0LF_1LG0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1959_02 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB0RG_0LB---_0RD---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB0LG_0RB---_0LD---_1LD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1959_03 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1RG_0LE0LA_1LE0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1LG_0RE0RA_1RE0LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1959_04 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1LC---_1LA1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1RC---_1RA1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1959_05 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LD1RC_1LE0LD_1RA1LG_0RA---_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1RD1LC_1RE0RD_1LA1RG_0LA---_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1959_06 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RE0LD_0LC1LD_0RE1RA_---0RG_1LG1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1959_07 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD1RE_1LB0LD_1RA0RC_1RG0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD1LE_1RB0RD_1LA0LC_1LG0RA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1959_08 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LC1RD_1LB0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_1RC1LD_1RB0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1959_09 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RE_1LE0LD_1RA0RF_0RE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LE_1RE0RD_1LA0LF_0LE0RG_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1959_10 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD1RF_1LE1RD_0LE1LA_0LG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD1LF_1RE1LD_0RE1RA_0RG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1959_11 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RE1LD_1LC0LD_0RG0RF_---0RB_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1LE1RD_1RC0RD_0LG0LF_---0LB_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1959_12 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0LE_1LB1RD_0RF---_1RF0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0RE_1RB1LD_0LF---_1LF0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1959_13 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB1LE_0RF1RE_0LB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB1RE_0LF1LE_0RB0LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1959_14 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD0RA_1LE1RD_0LF0LE_0RA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD0LA_1RE1LD_0RF0RE_0LA0RD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1959_15 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD1RA_1RE---_1LE1LF_1RB0LF_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_0RD1LA_1LE---_1RE1RF_1LB0RF_0LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1959_16 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1LB_0RF0LE_0LB1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1RB_0LF0RE_0RB1LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1959_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LB_1RF1LF_1RA---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RB_1LF1RF_1LA---_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1959_18 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_0LE0RG_0RF1LD_1LE1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_0RE0LG_0LF1RD_1RE1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1959_19 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1RC_0RB0LD_1RF0LE_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1LC_0LB0RD_1LF0RE_0LG---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1959_20 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE0LF_1RF1RA_0RA---_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE0RF_1LF1LA_0LA---_1RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1959_21 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1RF_1RF1LC_0LE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1LF_1LF1RC_0RE0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1959_22 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_1LE0LD_0RF1RA_0RC1RE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_1RE0RD_0LF1LA_0LC1LE_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1959_23 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RB0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LB0RA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1959_24 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1LB_1LE1RC_0RF0LE_1LD1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1RB_1RE1LC_0LF0RE_1RD1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
