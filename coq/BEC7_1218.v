(* BEC7_1218.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1218) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1218_00 : ~halts (TM_from_str "1RB0RB_1LA0RC_1RD0RG_1LE1RD_0RF0LE_0LD0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA0LC_1LD0LG_1RE1LD_0LF0RE_0RD0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1218_01 : ~halts (TM_from_str "1RB0RB_1LA1RC_1LD0RC_0LE1LD_0RB0LF_0LG0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_1218_02 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LA0LD_1LE1LF_1LB1RF_---0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RA0RD_1RE1RF_1RB1LF_---0RG_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1218_03 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0RF1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1218_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_0LB1RE_1LD1RF_1LA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LD0RC_0RB1LE_1RD1LF_1RA0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1218_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_1RG1RF_1RD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_1LG1LF_1LD0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1218_06 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LE1LC_0RF1LF_0RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RE1RC_0LF1RF_0LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1218_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1RF_1LE1RD_0RC0LE_0RG0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1LF_1RE1LD_0LC0RE_0LG0LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1218_08 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD---_1LE0RD_0LE0LF_1RF1RG_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD---_1RE0LD_0RE0RF_1LF1LG_1RE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1218_09 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0LG_0LE1LD_1RA1LF_1LD1LC_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1218_10 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0RD_1RE1RC_0RF0LE_1LG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LF0LD_1LE1LC_0LF0RE_1RG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1218_11 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1218_12 : ~halts (TM_from_str "1RB0RC_0RC0LF_1LD0RA_1LE0LD_0LA0RD_1LG1RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1218_13 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RD1LA_0LB1LE_1RF1LE_1RG0RF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1218_14 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RA1RD_1RA0LE_1LD1LE_0RG1LF_---0RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1218_15 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LF0LD_1LE1RF_0RA0LE_1RD0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LG_1RF0RD_1RE1LF_0LA0RE_1LD0LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1218_16 : ~halts (TM_from_str "1RB0RC_1RC1RC_1LD0RA_---0LE_1RF1LE_1RC1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1218_17 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RA1LC_1RE1RD_1LF0RE_0LF0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LA1RC_1LE1LD_1RF0LE_0RF0RC_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1218_18 : ~halts (TM_from_str "1RB0RD_0RC---_0LD0RE_1LE0LA_1RF0LE_0RG1RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_0RD0LE_1RE0RA_1LF0RE_0LG1LF_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1218_19 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LA_1LE1RC_0LF0LE_1RF1RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RA_1RE1LC_0RF0RE_1LF1LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1218_20 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RA_1LE1LA_1RF0LE_0RC1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LA_1RE1RA_1LF0RE_0LC1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1218_21 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RF_1LE0RE_1RB0LE_1RB1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LF_1RE0LE_1LB0RE_1LB1LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1218_22 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LA1RF_0LB1LE_1LB0RG_---1RB_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RA1LF_0RB1RE_1RB0LG_---1LB_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1218_23 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LB0RG_1LF1RE_1RD---_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LD_1RB0LG_1RF1LE_1LD---_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1218_24 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RG_1LD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
