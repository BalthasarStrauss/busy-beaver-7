(* BEC7_905.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 905) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_905_00 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD0RB_1LE1RC_0LF0LE_0RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RG_1LD0LB_1RE1LC_0RF0RE_0LG1RD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_905_01 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD---_1LB0RA_0LB0RF_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD---_1RB0LA_0RB0LF_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_905_02 : ~halts (TM_from_str "1RB1RF_0RC1RA_0LD0RD_1LE0RG_1RB0LE_1LC---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LA_0RD0LD_1RE0LG_1LB0RE_1RC---_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_905_03 : ~halts (TM_from_str "1RB1RF_0RC1RA_0LD0RD_1LE1LB_1RB0LE_1RG1LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LA_0RD0LD_1RE1RB_1LB0RE_1LG1RC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_905_04 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1RA_1LE1RB_1RB0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1LA_1RE1LB_1LB0RE_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_905_05 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD1RC_1RB1RF_1RC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LE_1RD1LC_1LB1LF_1LC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_905_06 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD---_1RE1LD_0RA0RE_1LG0RF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_905_07 : ~halts (TM_from_str "1RB1RF_1LC---_0LE1LD_1LE0RG_1RA0LC_0LG1RE_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0RE1RD_1RE0LG_1LA0RC_0RG1LE_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_905_08 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RD0LC_0RE1RB_1LB1RA_1RD0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_1LD0RC_0LE1LB_1RB1LA_1LD0LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_905_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA1RD_1LE0RD_0LE0LC_---1RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA1LD_1RE0LD_0RE0RC_---1LG_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_905_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_---0RF_0RG0RA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_0LG0LA_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_905_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_---0RF_1LG0RA_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1RG0LA_0LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_905_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_0RG0RF_1RC0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_0LG0LF_1LC0LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_905_13 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RE_0LE---_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD0LE_0RE---_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_905_14 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RF_1LE1RA_0LE0LA_1LE0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD1LF_1RE1LA_0RE0RA_1RE0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_905_15 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RE_1LA---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LE_1RA---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_905_16 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RB_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RB0LB_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_905_17 : ~halts (TM_from_str "1RB1RG_0LB0LC_1LD1RF_1LE1RD_0RC0LE_---0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB0RC_1RD1LF_1RE1LD_0LC0RE_---0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_905_18 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LE1LD_0LC---_1LF1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_905_19 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RF1LD_0RE0LD_0LA1RC_1LA---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LG_1LF1RD_0LE0RD_0RA1LC_1RA---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=10 *)
Lemma bec7_905_20 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RF1LD_0RE0LD_0LA1RC_0RG---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RA_1LF1RD_0LE0RD_0RA1LC_0LG---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_905_21 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RG_1LE1RD_0RF0LE_1LD1RC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LG_1RE1LD_0LF0RE_1RD1LC_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_905_22 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0LB_1RE0RC_1LF0RA_0LB1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0RB_1LE0LC_1RF0LA_0RB1RB_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_905_23 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD---_1LE1RD_0RF0LE_1LD1RB_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD---_1RE1LD_0LF0RE_1RD1LB_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_905_24 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1RF_0LF0LE_0RG1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1LF_0RF0RE_0LG1RB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
