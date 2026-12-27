(* BEC7_1870.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1870) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1870_00 : ~halts (TM_from_str "1RB1RF_0LC0RF_0RG1LD_1LE0LD_1RB1LA_1RA1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_0LG1RD_1RE0RD_1LB1RA_1LA1LC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1870_01 : ~halts (TM_from_str "1RB1RF_0LC1RA_1RA1RD_1LE0RG_0LE0LC_---1LD_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LA_1LA1LD_1RE0LG_0RE0RC_---1RD_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1870_02 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_---0RF_1RG0RA_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_---0LF_1LG0LA_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1870_03 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA1RC_1RE1RD_1LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RA1LC_1LE1LD_1RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1870_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RC_0LD0LE_1RA1RC_---1RG_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LC_0RD0RE_1LA1LC_---1LG_1RE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1870_05 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_0RE0LD_0LA1LC_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_0LE0RD_0RA1RC_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1870_06 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD1RE_1LE---_1LA1LB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_0LD1LE_1RE---_1RA1RB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1870_07 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0RC_0LD1LE_0RF1LG_---1RA_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0LC_0RD1RE_0LF1RG_---1LA_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1870_08 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE0RE_1RB0LE_0LC0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE0LE_1LB0RE_0RC0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_1870_09 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_1LE0LD_0RA1RG_1RC1RE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_1RE0RD_0LA1LG_1LC1LE_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1870_10 : ~halts (TM_from_str "1RB1RF_1LC---_1LD0LB_1LE1LC_0LF1LD_1RG0LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1870_11 : ~halts (TM_from_str "1RB1RF_1LC---_1RA0RD_1LE1RD_1LC0LE_0RG1RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA0LD_1RE1LD_1RC0RE_0LG1LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1870_12 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD1RC_1LE0LD_0RA0RG_0RA---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RE_1RD1LC_1RE0RD_0LA0LG_0LA---_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1870_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LC0LD_1RA1RG_1LD1RE_1RC---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RC0RD_1LA1LG_1RD1LE_1LC---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1870_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LD_0LE1LB_1LF0LD_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RD_0RE1RB_1RF0RD_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1870_15 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RB1LB_1RA0LE_0LD---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1870_16 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1LE0LG_1RF---_1RC0RA_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1RE0RG_1LF---_1LC0LA_0LB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1870_17 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1LE0RC_0RA0RG_0RA0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1RE0LC_0LA0LG_0LA0LE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1870_18 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LD0LC_1LE1LC_1RE0RA_0RC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1RD0RC_1RE1RC_1LE0LA_0LC0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1870_19 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LC_0RD1RE_1LD0RF_1LG0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RC_0LD1LE_1RD0LF_1RG0LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1870_20 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RF_1RE1RA_0LE0LA_1LE0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD1LF_1LE1LA_0RE0RA_1RE0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1870_21 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LE_0RE0LD_1LC1RA_0RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0RE_0LE0RD_1RC1LA_0LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1870_22 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD0LC_1LE1LF_---1LC_0LE0RG_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1LD0RC_1RE1RF_---1RC_0RE0LG_0LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1870_23 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD0RE_1LB---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RB_0LD0LE_1RB---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1870_24 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD1RE_1LB0LD_1RA0RC_0RG0LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD1LE_1RB0RD_1LA0LC_0LG0RA_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.
