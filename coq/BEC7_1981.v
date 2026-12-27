(* BEC7_1981.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1981) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1981_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC1LB_1RA0RG_1RB1RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RC1RB_1LA0LG_1LB1LE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1981_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA0RD_1LE1RD_0LC0LE_---0RG_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA0LD_1RE1LD_0RC0RE_---0LG_1LD1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1981_02 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE1RG_0RA0LE_1LA1RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0LA0RD_1RE1LG_0LA0RE_1RA1LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1981_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LC0LD_1LE---_1LF0RG_1RG0LD_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RC0RD_1RE---_1RF0LG_1LG0RD_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1981_04 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_0LB1RE_1LB0RB_1LE0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_0RB1LE_1RB0LB_1RE0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1981_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_0LF0RA_---0LG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_0RF0LA_---0RG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1981_06 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LD1RC_1LE0LD_1RA1LG_0RG---_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1RD1LC_1RE0RD_1LA1RG_0LG---_1LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1981_07 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RA_1LE1RD_1LF0LE_0RA0LG_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LA_1RE1LD_1RF0RE_0LA0RG_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1981_08 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1LF0RE_1RD0RE_0RC0LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1RF0LE_1LD0LE_0LC0RG_0RF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1981_09 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1LF0RE_1RD0RE_0RC0LG_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1RF0LE_1LD0LE_0LC0RG_0RF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1981_10 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RC_0LE0LD_1RE0RF_0LG1RA_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LC_0RE0RD_1LE0LF_0RG1LA_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1981_11 : ~halts (TM_from_str "1RB1RF_1RC0LE_0LD1LA_0LE1LC_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1981_12 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD---_0LE0LD_1LF0RG_0RA0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RD---_0RE0RD_1RF0LG_0LA0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1981_13 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RD_1RA1LE_1RC0LE_1RG0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LD_1LA1RE_1LC0RE_1LG0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1981_14 : ~halts (TM_from_str "1RB1RF_1RC1RA_0RD1RE_0RE---_1LB0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0LD1LE_0LE---_1RB0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1981_15 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RF_0RA1LE_0LC0LE_0LG0RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LF_0LA1RE_0RC0RE_0RG0LD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1981_16 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD1RF_1LE1RD_0LE1LA_1LG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD1LF_1RE1LD_0RE1RA_1RG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1981_17 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_0LC0LD_1LF0RB_0RG1RC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE1RD_0RC0RD_1RF0LB_0LG1LC_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1981_18 : ~halts (TM_from_str "1RB1RG_0LC0LB_0RD1LB_1LE0RD_0RF1RC_1RG1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_0LD1RB_1RE0LD_0LF1LC_1LG1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1981_19 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RE0RD_1LB1RD_0RF0RA_1LC1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1LE0LD_1RB1LD_0LF0LA_1RC1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1981_20 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RA0RD_1LE1RD_0LC0LE_1LC1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LA0LD_1RE1LD_0RC0RE_1RC1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_1981_21 : ~halts (TM_from_str "1RB1RG_0LC0RG_---1RD_1LE1LB_1LG0LF_1LD0LG_1RA1RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F G (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1981_22 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0LC_1LE1RF_1LC1RE_1RE0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0LD0RC_1RE1LF_1RC1LE_1LE0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1981_23 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LE_1LE0LD_0RA1RF_1LD1RF_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0RE_1RE0RD_0LA1LF_1RD1LF_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1981_24 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0LF_1LE---_1LC1LF_1LA0LA_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
