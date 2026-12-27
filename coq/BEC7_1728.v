(* BEC7_1728.v — 19 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1728) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1728_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RA1LD_1RE0LE_---1RC_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LA1RD_1LE0RE_---1LC_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1728_01 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RD_---1RE_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LD_---1LE_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1728_02 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0RB_1LA0LE_---1RA_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0LB_1RA0RE_---1LA_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1728_03 : ~halts (TM_from_str "1RB1RF_1RC1RG_0LD---_1LE1RD_0LE1LA_1LE0RF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_0RD---_1RE1LD_0RE1RA_1RE0LF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1728_04 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RB_1RA0LE_0LD1LC_---1RA_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LB_1LA0RE_0RD1RC_---1LA_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1728_05 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0RD_1RE0LD_0RF1RE_1LC1RA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RD0LD_1LE0RD_0LF1LE_1RC1LA_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1728_06 : ~halts (TM_from_str "1RB1RG_0LC---_1LE0RD_1RC1RD_1RG0LF_0LE1LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RE0LD_1LC1LD_1LG0RF_0RE1RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1728_07 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LE1LD_0LC---_0LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1728_08 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RA1RD_1LE0RD_0LE0LC_1LC1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LA1LD_1RE0LD_0RE0RC_1RC1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1728_09 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB1RD_---0LF_0RG1RF_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB1LD_---0RF_0LG1LF_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1728_10 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RC_0LD0LE_1LF1RF_0RA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LC_0RD0RE_1RF1LF_0LA0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1728_11 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD1RC_0LE0LD_0RA0LF_1LE1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RF_1RD1LC_0RE0RD_0LA0RF_1RE1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1728_12 : ~halts (TM_from_str "1RB1RG_0RC1LF_1RD0RB_1LE1RC_0RF0LE_0LD1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RF_1LD0LB_1RE1LC_0LF0RE_0RD1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1728_13 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE0LB_1LF---_1RA0RG_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE0RB_1RF---_1LA0LG_0LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1728_14 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RF_1LC1RE_0LE0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RC_1RE1LF_1RC1LE_0RE0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1728_15 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RF_1LB0LE_1LD0LD_0RC0RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1728_16 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RE_1LC---_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1728_17 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD---_1LE1LD_1RF0LG_0RF1RA_0LE1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1728_18 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD1LA_0LE0LD_1RE0RF_1RC0RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD1RA_0RE0RD_1LE0LF_1LC0LC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
