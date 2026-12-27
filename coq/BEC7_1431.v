(* BEC7_1431.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1431) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1431_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RE0LD_0LC0LG_1RF---_1RB0LB_1RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LE0RD_0RC0RG_1LF---_1LB0RB_1LG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1431_01 : ~halts (TM_from_str "1RB0RC_1LC0RE_---0RD_1RE1RD_1LF0RD_1RA0LG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_---0LD_1LE1LD_1RF0LD_1LA0RG_0RF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1431_02 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LC0LC_1LB1RF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RC0RC_1RB1LF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1431_03 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RG_1RD0RE_1RF1RD_1LG1LF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0RD1LG_1LD0LE_1LF1LD_1RG1RF_0LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E F (@nil Sym) (@nil Sym) [0;1] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1431_04 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RA_1LE1RG_1LF1RE_0RD0LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LA_1RE1LG_1RF1LE_0LD0RF_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1431_05 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RG_0LE1LA_0RC1LF_1LE0LF_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LG_0RE1RA_0LC1RF_1RE0RF_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1431_06 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD1RG_1LA1RD_1LF1RE_0LB0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LE_0LD1LG_1RA1LD_1RF1LE_0RB0RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1431_07 : ~halts (TM_from_str "1RB0RC_1RC1RC_1LD0RA_---0LE_0LF1LE_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1431_08 : ~halts (TM_from_str "1RB0RC_1RC1RC_1LD0RA_1RE0LD_1LF---_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1431_09 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_1RB0LE_---1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_1LB0RE_---1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1431_10 : ~halts (TM_from_str "1RB0RD_0RC1RB_1RD1RF_1LE1RD_1LA0LE_---1RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1LD1LF_1RE1LD_1RA0RE_---1LG_0RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1431_11 : ~halts (TM_from_str "1RB0RD_1LC---_0LG0RA_1LE1RA_1RF0LC_1RC0RE_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0RG0LA_1RE1LA_1LF0RC_1LC0LE_0LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1;0] [0;0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_1431_12 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD0LC_0LB1RE_0RF---_0RG0RF_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD0RC_0RB1LE_0LF---_0LG0LF_1RA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1431_13 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RF1LA_1LE1RD_0LC0LE_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LF1RA_1RE1LD_0RC0RE_1LG---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1431_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RA0LD_1RE0LF_1RA0RC_1LD0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0LA0RD_1LE0RF_1LA0LC_1RD0RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1431_15 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0RG_1LF1RF_1LA0LD_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1431_16 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA0RG_0RF0LE_1LD0LD_1LB0RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_1RA0LG_0LF0RE_1RD0RD_1RB0LC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1431_17 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA1LE_0RG0LE_1LF0RE_1RB0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_1RA1RE_0LG0RE_1RF0LE_1LB0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1431_18 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_0RG1LE_1RC0LE_0RC1RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_0LG1RE_1LC0RE_0LC1LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1431_19 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1431_20 : ~halts (TM_from_str "1RB0RE_0LB1LC_1LD1LC_0RE1RG_1RA1RF_---0RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1RC_1RD1RC_0LE1LG_1LA1LF_---0LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1431_21 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RC1RF_---0LG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LC1LF_---0RG_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1431_22 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RE_1RF0RD_1LG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LE_1LF0LD_1RG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1431_23 : ~halts (TM_from_str "1RB0RE_0RC0LF_0RD0RG_1LE1RC_1LF1RG_0LB---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_0LD0LG_1RE1LC_1RF1LG_0RB---_0LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1431_24 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1LG_1RA1RF_0RA---_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1RG_1LA1LF_0LA---_0LG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
