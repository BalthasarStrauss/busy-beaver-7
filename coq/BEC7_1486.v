(* BEC7_1486.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1486) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1486_00 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0RC1RF_1RG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0LC1LF_1LG0LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1486_01 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG1RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG1LC_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_1486_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0RA1LD_1LE0LD_0RF1RC_0RG1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0LA1RD_1RE0RD_0LF1LC_0LG1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D E [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1486_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG1RF_0LB---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG1LF_0RB---_1RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1486_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG1RF_0LB---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG1LF_0RB---_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1486_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RG1RF_0LB---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LG1LF_0RB---_1RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1486_06 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LC0LD_0LE1LF_1RE0RA_---0RC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RC0RD_0RE1RF_1LE0LA_---0LC_0LB0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1486_07 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LC0LD_1RE1LD_0RA1RF_1RF0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RC0RD_1LE1RD_0LA1LF_1LF0LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1486_08 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RF1LD_0LE0LD_0LC---_0RA0RC_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_0LF1RD_0RE0RD_0RC---_0LA0LC_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1486_09 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RC_0LD0LE_1LF0LF_1RG1LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD0LC_0RD0RE_1RF0RF_1LG1RF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1486_10 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD0RC_0LD0LE_0RA0LF_1LG0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD0LC_0RD0RE_0LA0RF_1RG0LE_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1486_11 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD1RA_1LB0RG_0LB1LF_0RD---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD1LA_1RB0LG_0RB1RF_0LD---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1486_12 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0RA_1RE0RG_1LB0RD_0LB1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD0LA_1LE0LG_1RB0LD_0RB1RE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1486_13 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD1RC_0LD1LE_1RA1RG_0RG---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LF_1RD1LC_0RD1RE_1LA1LG_0LG---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1486_14 : ~halts (TM_from_str "1RB1RB_0RC1RA_1LD1RF_1LE0RE_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LA_1RD1LF_1RE0LE_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1486_15 : ~halts (TM_from_str "1RB1RC_0LC0RA_---1RD_1LE1LA_1RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_---1LD_1RE1RA_1LA0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1486_16 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_0LA1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_0RA1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1486_17 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RB_0LE1LF_0LD1RA_0LA1LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LB_0RE1RF_0RD1LA_0RA1RG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1486_18 : ~halts (TM_from_str "1RB1RC_1LA---_1RD0RC_1LE1RC_0LG0LF_0RG0LE_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1LD0LC_1RE1LC_0RG0RF_0LG0RE_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1486_19 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_0LA1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_0RA1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1486_20 : ~halts (TM_from_str "1RB1RC_1RC0RE_0RD0RB_1LE0RD_0LE0LF_0RA1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LE_0LD0LB_1RE0LD_0RE0RF_0LA1RG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1486_21 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RB_0LF0LE_0LD1LC_0RA---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LB_0RF0RE_0RD1RC_0LA---_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1486_22 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1LE0RG_0RF1RE_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1RE0LG_0LF1LE_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1486_23 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RF_0RE0RG_0LC1RE_1LB0RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LF_0LE0LG_0RC1LE_1RB0LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1486_24 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RG_0RE---_1LF1RE_1RE1LC_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LG_0LE---_1RF1LE_1LE1RC_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
