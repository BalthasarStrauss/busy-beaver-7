(* BEC7_049.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 49) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_00 : ~halts (TM_from_str "1RB1RE_1RC0RE_0RD0RG_1LA1RD_1LF0RE_0LF0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LE_0LD0LG_1RA1LD_1RF0LE_0RF0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_01 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_0LD1LA_1LD0RE_0RC0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_0RD1RA_1RD0LE_0LC0LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_02 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_0LD1LA_1LD0RE_0RC1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_0RD1RA_1RD0LE_0LC1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_049_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LC0LD_1RE1RG_0RF1RA_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RC0RD_1LE1LG_0LF1LA_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_049_04 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1RC_1LE0LD_1RA0RC_0RG0LE_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1RD1LC_1RE0RD_1LA0LC_0LG0RE_1RE0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_049_05 : ~halts (TM_from_str "1RB1RF_0LC---_1RA0RD_1LE1RD_1LC0LE_0RG1RA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LA0LD_1RE1LD_1RC0RE_0LG1LA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_06 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA1RD_1LE0RD_0LE1LC_0RB0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1LA1LD_1RE0LD_0RE1RC_0LB0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_07 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD1LE_1RA1RC_0RG1RB_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD1RE_1LA1LC_0LG1LB_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_049_08 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_0RE0LD_0LA1LC_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_0LE0RD_0RA1RC_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_049_09 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD1RE_1LE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_0LD1LE_1RE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_049_10 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE0RE_1RB0LE_1LB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE0LE_1LB0RE_1RB0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA0RD_1LE1RD_0LC0LE_---0RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA0LD_1RE1LD_0RC0RE_---0LG_0RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_12 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1LE1RG_1LF1LD_0RD0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1RE1LG_1RF1RD_0LD0LA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_049_13 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RE0RG_0RA1RE_0LD---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LE0LG_0LA1LE_0RD---_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_14 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD1RF_1LE1RD_0LE1LA_0LD---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD1LF_1RE1LD_0RE1RA_0RD---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_049_15 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RF_0RE1RD_1LF0RA_1LB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LF_0LE1LD_1RF0LA_1RB1RD_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_16 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RC_0LD1LA_0LA0RF_1LC---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LC_0RD1RA_0RA0LF_1RC---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_049_17 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1RB_0LF0LE_0RG1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1LB_0RF0RE_0LG1RB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_049_18 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1RF_0LF0LE_0RG1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1LF_0RF0RE_0LG1LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_049_19 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RA1LD_1RE0LB_1RF0RE_1LD1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_0LA1RD_1LE0RB_1LF0LE_1RD1LE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_049_20 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_1RE1RB_0RF1RA_1LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_1LE1LB_0LF1LA_1RD1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_21 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_1RE1RB_0RF1RA_1LD1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_1LE1LB_0LF1LA_1RD1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_22 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF1RD_1LE0RD_0LE0LC_1RA0LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF1LD_1RE0LD_0RE0RC_1LA0RB_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_049_23 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF1RD_1LE0RD_0LE0LC_1RA1LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF1LD_1RE0LD_0RE0RC_1LA1RC_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_049_24 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LC1LD_0LF1RE_1RB1LE_0LA---_0LG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
