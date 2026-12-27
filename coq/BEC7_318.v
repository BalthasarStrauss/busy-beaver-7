(* BEC7_318.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 318) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_318_00 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LA0LB_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_318_01 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1RE---_1LA1RF_0RD0RA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1LE---_1RA1LF_0LD0LA_0RC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_318_02 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1LB0LC_---0RF_1RB1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1RB0RC_---0LF_1LB1LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_318_03 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1LB0LD_---0RF_1RB1RC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1RB0RD_---0LF_1LB1LC_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_318_04 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1LA_1RE---_1LF0RE_0LC1LF_1RF0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_318_05 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC0LD_1RE1LD_1LF0RE_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_318_06 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_318_07 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_0LF0LF_1RF0RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_0RF0RF_1LF0LG_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_318_08 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LD0RC_0LD0LE_1RF1LE_1LA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LD_1RD0LC_0RD0RE_1LF1RE_1RA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_318_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1LB1RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1RB1LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_318_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1LA1RF_1RG1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1RA1LF_1LG1LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_318_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RG0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LG0LD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_318_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LD1RF_1RE0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RD1LF_1LE0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_318_13 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LF0LD_1LE0LB_0RB---_1RG0LC_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_318_14 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_318_15 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_318_16 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RD1LB_1RA0RD_1LG0LF_---1LE_0RA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_318_17 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LE1LD_0LC0LD_0RF1LF_0RB---_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_0RE1RD_0RC0RD_0LF1RF_0LB---_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_318_18 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD1LA_0RG0LE_0LD1RF_1RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD1RA_0LG0RE_0RD1LF_1LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_318_19 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0RG_0LD0LE_1RF1RC_1RA---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_1RD0LG_0RD0RE_1LF1LC_1LA---_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=10 *)
Lemma bec7_318_20 : ~halts (TM_from_str "1RB1RC_0LC---_1RA1LD_1LE0LD_0RF0RG_1RC1RE_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1LA1RD_1RE0RD_0LF0LG_1LC1LE_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_318_21 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF0RG_0LE1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF0LG_0RE1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_318_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LD0RC_0LD0LE_1LA1LB_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LF_1RD0LC_0RD0RE_1RA1RB_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_318_23 : ~halts (TM_from_str "1RB1RC_1LC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_318_24 : ~halts (TM_from_str "1RB1RC_1LC0LB_1LD0RA_1LF1LE_0LB---_1RG1LF_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
