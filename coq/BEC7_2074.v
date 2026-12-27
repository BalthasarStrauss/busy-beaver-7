(* BEC7_2074.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2074) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_2074_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_0LC1LB_1RG0RF_0RG---_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1LA0RD_0RC1RB_1LG0LF_0LG---_0LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2074_01 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LF1RD_---1LB_1RA0LD_1RG0LC_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2074_02 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RF_0LD0LA_1LD0RE_1RE0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_0RD1LF_0RD0RA_1RD0LE_1LE0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2074_03 : ~halts (TM_from_str "1RB1RE_1RC0RB_0LD1LG_0LA0RE_0LF---_1LC1LD_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2074_04 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD1RG_0RE1RD_1LF0RE_0LF0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD1LG_0LE1LD_1RF0LE_0RF0RA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2074_05 : ~halts (TM_from_str "1RB1RE_1RC0RE_1RD---_1LE0RF_0RA0RF_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LE_1LD---_1RE0LF_0LA0LF_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_2074_06 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD1RA_1LE0LD_0LF0LF_1LA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD1LA_1RE0RD_0RF0RF_1RA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2074_07 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_0LD1LA_1LD0RE_0RC1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_0RD1RA_1RD0LE_0LC1LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2074_08 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_1LE0LD_0RA0RF_0RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_1RE0RD_0LA0LF_0LA0RG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2074_09 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD1RA_0RE1RD_1LF0RD_0LF0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_0RD1LA_0LE1LD_1RF0LD_0RF0RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2074_10 : ~halts (TM_from_str "1RB1RE_1RC1RG_0RD0RG_1LE---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_0LD0LG_1RE---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2074_11 : ~halts (TM_from_str "1RB1RF_0LC0LB_1LE0LD_1RA1LB_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2074_12 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE0RD_1RB0LE_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE0LD_1LB0RE_0RD0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2074_13 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LE1RG_0LE0LA_1LE0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RE1LG_0RE0RA_1RE0LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_2074_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1LE0RG_0LE0LA_1LE0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1RE0LG_0RE0RA_1RE0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2074_15 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0LC1LB_0RF---_1LF1RA_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE0RD_0RC1RB_0LF---_1RF1LA_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2074_16 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LG1LD_1RE1LD_0RF0RE_0LB0RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_2074_17 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_1LE---_1LF1RA_0RB0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_1RE---_1RF1LA_0LB0LG_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C F [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2074_18 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LC_1LE1LG_1RF0RA_0RC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0RC_1RE1RG_1LF0LA_0LC0LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_2074_19 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RB0LD_1RE0LC_1LA1RG_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1LB0RD_1LE0RC_1RA1LG_0LE0LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2074_20 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD0LC_1RE1LE_0RA0RF_1RE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD0RC_1LE1RE_0LA0LF_1LE0RG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2074_21 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RD1RE_0RA0LE_0LG---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LD1LE_0LA0RE_0RG---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=001 *)
Lemma bec7_2074_22 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LE0LD_1LB0LD_0RF0LE_0RB---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_0RE0RD_1RB0RD_0LF0RE_0LB---_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2074_23 : ~halts (TM_from_str "1RB1RF_1RC---_0LC1LD_1RA1RE_1LC0RE_0RG1LF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RC1RD_1LA1LE_1RC0LE_0LG1RF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_2074_24 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RC_1LE1RA_0LC1LD_1LE0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.
