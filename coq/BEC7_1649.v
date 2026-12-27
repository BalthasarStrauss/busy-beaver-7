(* BEC7_1649.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1649) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1649_00 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA0RF_1LE1RD_0LA0LE_1LA1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_0RA0LF_1RE1LD_0RA0RE_1RA1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1649_01 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LD_1LF0LG_1LA1RE_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1649_02 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1649_03 : ~halts (TM_from_str "1RB0RE_0LB0LC_1RD1LC_1RE1RA_1RF0RG_1LB0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1LD1RC_1LE1LA_1LF0LG_1RB0LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=11 *)
Lemma bec7_1649_04 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0LC_1RA0RA_0LE0LG_---1RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat C A E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1649_05 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE0LD_1LB---_1RF1LE_0RA0RF_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1649_06 : ~halts (TM_from_str "1RB0RE_0LC1LF_0LD1LC_1RE0LC_1RA0RA_1RD0LG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1649_07 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RC_1LA1LG_1LF1RE_0RC0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD1LC_1RA1RG_1RF1LE_0LC0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1649_08 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RF_1LE0RG_1RB0LE_0LA0RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LF_1RE0LG_1LB0RE_0RA0LD_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1649_09 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_1LC---_1LF1RE_1LG0LF_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_1RC---_1RF1LE_1RG0RF_0LG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1649_10 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1LD_0LB1LG_1RF0LE_0RF0RA_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1649_11 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1LD_0LB1RG_1RF0LE_0RF0RA_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1649_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE0LD_0LC1LB_0LB1RF_1RB0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LE0RD_0RC1RB_0RB1LF_1LB0LG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1649_13 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_1LF1RF_1LG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_1RF1LF_1RG0LA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1649_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_0RE1LG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_0LE1RG_1LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1649_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RG_1LF---_0RF1RD_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LG_1RF---_0LF1LD_0LE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1649_16 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RD_1LA1RD_1LF1RE_0LG0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LD_1RA1LD_1RF1LE_0RG0RF_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1649_17 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LC_1RE0LC_1RE0RF_1RA1RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RC_1LE0RC_1LE0LF_1LA1LD_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1649_18 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_1RE0RG_1LG1RA_0LE0RA_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C A B [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1649_19 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RD_1RC0LE_0RA0LD_1RG1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD1LD_1LC0RE_0LA0RD_1LG1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1649_20 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE0LD_0LE---_1RF1LG_1RG0RA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1649_21 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD---_1RE1RD_1LF0RA_1RB1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD---_1LE1LD_1RF0LA_1LB1RB_0RB0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1649_22 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE---_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE---_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1649_23 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE1RF_0LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE1LF_0RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1649_24 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE1RF_1LB---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE1LF_1RB---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
