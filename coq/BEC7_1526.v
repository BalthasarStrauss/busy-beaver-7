(* BEC7_1526.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1526) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1526_00 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD0RC_1RG1LE_---0LF_1RA0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=01 *)
Lemma bec7_1526_01 : ~halts (TM_from_str "1RB1RA_0LB1RC_1LD0RE_1RA1LC_0RG1RF_---0RB_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RB1LC_1RD0LE_1LA1RC_0LG1LF_---0LB_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B [0;0] [0;0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1526_02 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RC1RD_1LE---_0RB0LF_0LG1LF_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LA_1LC1LD_1RE---_0LB0RF_0RG1RF_1LE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1526_03 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RE_1LE0RD_0LE0LF_1RG1LF_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD0LE_1RE0LD_0RE0RF_1LG1RF_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1526_04 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0LC_1RE1LC_1RF0RE_1LF0LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1526_05 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0RB_1LE1RC_1LF0LE_0RA0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD0LB_1RE1LC_1RF0RE_0LA0RE_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1526_06 : ~halts (TM_from_str "1RB1RA_1LC---_0LC1LD_1RE0LD_0RF1RA_1RF1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_0RC1RD_1LE0RD_0LF1LA_1LF1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1526_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1RG_1RA0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1LG_1LA0LB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1526_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF1LD_1RB0LD_0RA0LC_1RG---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF1RD_1LB0RD_0LA0RC_1LG---_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1526_09 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LD1LC_1LE1LD_1RF0LE_0RF0RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1526_10 : ~halts (TM_from_str "1RB1RB_0RC---_1LD1RC_1RD1LE_1RA1RF_1LG0RF_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1RD1LC_1LD1RE_1LA1LF_1RG0LF_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1526_11 : ~halts (TM_from_str "1RB1RB_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LG_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1526_12 : ~halts (TM_from_str "1RB1RB_1LC1RB_1LD0LC_0RD1RE_0RF0LA_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LB_1RD0RC_0LD1LE_0LF0RA_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1526_13 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0RC_0LD1LE_1RA1LE_---1RG_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD0LC_0RD1RE_1LA1RE_---1LG_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1526_14 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0LC_0RG1RE_---1LF_1LC1RF_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_1RD0RC_0LG1LE_---1RF_1RC1LF_0LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1526_15 : ~halts (TM_from_str "1RB1RC_0LC0LB_0RE1RD_1LB1RD_1LF0RG_0RA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RB_0LE1LD_1RB1LD_1RF0LG_0LA0RC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1526_16 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0RE_1LE1LG_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1526_17 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1526_18 : ~halts (TM_from_str "1RB1RC_1RC1LB_1LD0RC_1RA0LE_---1LF_1LG0LF_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1526_19 : ~halts (TM_from_str "1RB1RD_0LC---_0LG0RD_1RE0RA_1LF1RC_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_0RG0LD_1LE0LA_1RF1LC_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1526_20 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RA1LD_0RD1LE_0LC---_1RA0LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1526_21 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD1LG_0LE0RD_0LA1LF_1LB---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1526_22 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0LD_0RE0RF_1LB1RE_---0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0RD_0LE0LF_1RB1LE_---0LG_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1526_23 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0LC_0RA1RE_1LC1RE_0RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD0RC_0LA1LE_1RC1LE_0LG---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1526_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1RG0LF_---1LD_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.
