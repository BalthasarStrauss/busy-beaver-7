(* BEC7_586.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 586) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_586_00 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RA_0LE0RB_1LB1LF_0LD0LE_1LD---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D B (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_586_01 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_0RF0LE_0LA---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_0LF0RE_0RA---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_586_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_0LC1LB_1RB1RF_---0LG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_0RC1RB_1LB1LF_---0RG_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_586_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_0RE0LB_1RF---_1LB0RD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_0LE0RB_1LF---_1RB0LD_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_586_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1LE0RF_1LF0LG_1RA---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1RE0LF_1RF0RG_1LA---_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_586_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF0LA_1LD0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF0RA_1RD0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_586_06 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_1RE0RF_1RA1RF_0RD0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_586_07 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_0LE0RA_0RB0LF_0RE1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_0RE0LA_0LB0RF_0LE1LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_586_08 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE1LE_0LF1RE_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE1RE_0RF1LE_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_586_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0RF0RA_0LC---_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0LF0LA_0RC---_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_586_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RC1LD_1LE1RD_0RB0LE_---0RA_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0LC1RD_1RE1LD_0LB0RE_---0LA_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_586_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1RC_1LE0LD_0RB0LD_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1LC_1RE0RD_0LB0RD_0LA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_586_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RB_0RA0LE_0LD1LF_1LD---_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD0LB_0LA0RE_0RD1RF_1RD---_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_586_13 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD0LC_1RF0RE_1LC1RE_1RA---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RD_0RD0RC_1LF0LE_1RC1LE_1LA---_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_586_14 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RC_0RE0LD_0LC0RF_1LG---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LC_0LE0RD_0RC0LF_1RG---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_586_15 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RC_1LE0LD_0RB0LD_0RA1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LC_1RE0RD_0LB0RD_0LA1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_586_16 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_0RE1RD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_0LE1LD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_586_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RA1RE_1LF1LG_1LA0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_586_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE---_1LF1LG_1LA0LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_586_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1LA0RG_1LF1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_586_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF0LE_1RD0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_586_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LF_0LF0LE_1RA0RG_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_586_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1LD_0LE0LG_1RA---_0LE1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_586_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_0RB0LF_---1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_586_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1LF0LG_0RF1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
