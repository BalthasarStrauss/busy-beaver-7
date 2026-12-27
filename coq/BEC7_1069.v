(* BEC7_1069.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1069) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1069_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LG_0LF0RF_1RD0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RG_0RF0LF_1LD0RC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1069_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1RG_1RA1RF_0LD---_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1LG_1LA1LF_0RD---_0LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1069_02 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RD1RC_1LA0RG_1LF0RE_0LF0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_0LD1LC_1RA0LG_1RF0LE_0RF0RA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1069_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1RE0LF_1RA0RF_0RB1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_1LE0RF_1LA0LF_0LB1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1069_04 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1069_05 : ~halts (TM_from_str "1RB0RF_0LC1RE_---1LD_1LA0LA_0RE0RA_0LG1RC_0LD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1069_06 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE0LD_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE0RD_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1069_07 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE---_1RB0LE_0RG---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE---_1LB0RE_0LG---_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1069_08 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0RD_1LE1LF_1RB0LE_1RG0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0LD_1RE1RF_1LB0RE_1LG0LE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1069_09 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RD_1LE1RA_1RB0LE_0RG0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LD_1RE1LA_1LB0RE_0LG0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1069_10 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD---_1RE1LD_1RF0RE_1LG0RF_0LB0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1069_11 : ~halts (TM_from_str "1RB0RF_1LC---_0LC0LD_1RE1RG_1RA1RF_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RC0RD_1LE1LG_1LA1LF_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1069_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LA1LG_0RB1RA_0LC1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1069_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LC1LD_1RD1RE_0RA1LA_---0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RC1RD_1LD1LE_0LA1RA_---0LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1069_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0RA---_1RG---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA---_1LG---_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1069_15 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RG_0RA1RE_1RA---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LG_0LA1LE_1LA---_0RB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1069_16 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE1LG_0RA1RE_1RA---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE1RG_0LA1LE_1LA---_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1069_17 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_1RC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1LC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1069_18 : ~halts (TM_from_str "1RB0RF_1LC1RF_---1RD_1LE1RD_1LA0LE_0RA0LG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_---1LD_1RE1LD_1RA0RE_0LA0RG_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1069_19 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RB0LD_1LE0LD_1RA0LC_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0LB0RD_1RE0RD_1LA0RC_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1069_20 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LC0LD_0LE1LC_1RF1LD_0RA---_0LC0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A G [0;1] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1069_21 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD0RB_0RA0LE_0LD1LC_0RG1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD0LB_0LA0RE_0RD1RC_0LG1LD_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1069_22 : ~halts (TM_from_str "1RB0RF_1RC0RD_0RD0RB_1RE0RG_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_0LD0LB_1LE0LG_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1069_23 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0RD_1LE1RD_---1RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0LD_1RE1LD_---1LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1069_24 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RF_0RA1LE_0LD0LE_0RA0LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LF_0LA1RE_0RD0RE_0LA0RG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.
