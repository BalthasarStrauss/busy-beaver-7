(* BEC7_396.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 396) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_396_00 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RA1LD_0LE1LD_1RA0LF_0RB1LG_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_396_01 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RA1LD_0LE1LD_1RA0LF_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_396_02 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RC_0RE1RG_1LF1RE_0LA0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LC_0LE1LG_1RF1LE_0RA0RF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_396_03 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_1LA0RG_1LF1RE_0LA0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_1RA0LG_1RF1LE_0RA0RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_396_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0LC1LB_0LF0RG_1RA---_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_0RC1RB_0RF0LG_1LA---_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_396_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0LC1LB_0LF1LG_1RA1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_0RC1RB_0RF1RG_1LA1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_396_06 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LD1RC_0RB0LD_1LG0RF_1RA0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1RD1LC_0LB0RD_1RG0LF_1LA0RE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_396_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_1LC0RF_1RG1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_1RC0LF_1LG1LE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_396_08 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0LE0RC_0RF0RG_1RA1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0RE0LC_0LF0LG_1LA1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_396_09 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RG_1LA---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LG_1RA---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_396_10 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD1RC_1LA0LD_1RF0LB_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD1LC_1RA0RD_1LF0RB_1LB0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_396_11 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD0LC_0RB1RA_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD0RC_0LB1LA_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_396_12 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LC0RD_1LA1RD_1LF1RE_0LA0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RC0LD_1RA1LD_1RF1LE_0RA0RF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_396_13 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RA_1LE1RD_0RC0LE_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD1LA_1RE1LD_0LC0RE_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_396_14 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE0LD_0LE---_1RF1LG_1RC0RA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_396_15 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD---_1RE0RG_1LF0RA_1RB1LB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD---_1LE0LG_1RF0LA_1LB1RB_0RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B G [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_396_16 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0RE0LE_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0LE0RE_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_396_17 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD1LF_1RE0LD_0RE1RA_1LG0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_396_18 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1RC_0RB0LD_1RA1LF_1RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1LC_0LB0RD_1LA1RF_1LG1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_396_19 : ~halts (TM_from_str "1RB0RF_1LC1LA_---1LD_0LE0LD_0RA0LG_1RG1RF_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_---1RD_0RE0RD_0LA0RG_1LG1LF_1RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_396_20 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LE1LD_0LB---_1RF1LC_0RA0LG_1RE1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat C A F [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_396_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE0LD_1LB0LG_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE0RD_1RB0RG_1RC0LC_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_396_22 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1LG_0RA1RE_1RA---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1RG_0LA1LE_1LA---_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_396_23 : ~halts (TM_from_str "1RB0RF_1RC1RB_0LD---_0LD0LE_1RA1LE_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_0RD---_0RD0RE_1LA1RE_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_396_24 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RB_0RA0LE_0LD1LC_1LE1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0LB_0LA0RE_0RD1RC_1RE1LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
