(* BEC7_1665.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1665) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1665_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0LD_0LC0RF_0RD---_1LA1RF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LE0RD_0RC0LF_0LD---_1RA1LF_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1665_01 : ~halts (TM_from_str "1RB0LB_1RC0RB_0LD1RB_1LE1LD_1RC1LF_---0LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D B C [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1665_02 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1665_03 : ~halts (TM_from_str "1RB0LC_0LA0RF_0RD0LC_1LE1RB_1LC1RE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0LD0RC_1RE1LB_1RC1LE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1665_04 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RG_1LE---_1RF0LE_0RC0RA_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LG_1RE---_1LF0RE_0LC0LA_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1665_05 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LF_1RE0LC_1RF1RE_1LA0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_0RD1RF_1LE0RC_1LF1LE_1RA0LE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1665_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1LE0LF_1LB0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1665_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0RC_1LE1RC_0LF---_1LA0LE_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD0LC_1RE1LC_0RF---_1RA0RE_1LG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1665_08 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD1RC_0LE1LD_1RF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1665_09 : ~halts (TM_from_str "1RB0LC_1LA1RA_0RD0LA_1RE0RF_1RF1RC_1LA1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LA_0LD0RA_1LE0LF_1LF1LC_1RA1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1665_10 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LC_0RE0RD_1LF0LC_0LG1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1665_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1665_12 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RG1RA_1LA1LE_1LA1LF_0LA---_1LF0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat D C G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1665_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1LD_1LA1LD_0RB1RE_0RD1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1665_14 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA1LF_1LB0LE_1LD---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1665_15 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RD_0RC1LE_1LA0LG_1LB0LG_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1665_16 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LA0RF_1LF0LE_1RD---_0RC0LB_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1665_17 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0LF_1LA1LE_---0LC_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1665_18 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1RC1RF_1RB---_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1LC1LF_1LB---_0RD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1665_19 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_0LA1LE_1LA0RG_1RE1RA_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA---_0RA1RE_1RA0LG_1LE1LA_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1665_20 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD---_1LE0RD_0LE1LF_1RG0RA_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD---_1RE0LD_0RE1RF_1LG0LA_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1665_21 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RG_0RE1RD_1LF0LA_1LA1RG_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LG_0LE1LD_1RF0RA_1RA1LG_0LD1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1665_22 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RA_1LE---_1LA1LF_0LA0LD_0RB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1665_23 : ~halts (TM_from_str "1RB0LE_1LC---_1LA0RD_1RC1RD_0LA1LF_1RG1LG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1RA0LD_1LC1LD_0RA1RF_1LG1RG_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1665_24 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA1LE_1LG0RF_---1RC_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
