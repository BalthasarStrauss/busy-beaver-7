(* BEC7_370.v — 21 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 370) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_370_00 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RC_1LE0LD_1RA0RF_0RE0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LC_1RE0RD_1LA0LF_0LE0RC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_370_01 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD1RF_1LE1RD_0LE1LA_1LE---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD1LF_1RE1LD_0RE1RA_1RE---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_370_02 : ~halts (TM_from_str "1RB1RG_0LC0RB_1LE1LD_0LB---_1LF1LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_370_03 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LC1LA_1RE1LD_0RF1RE_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_0RC1RA_1LE1RD_0LF1LE_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_370_04 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0LC_1LE1RF_1LC1RE_---0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0LD0RC_1RE1LF_1RC1LE_---0LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_370_05 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RC_0LE0LD_0RA1LF_1LE1RB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LC_0RE0RD_0LA1RF_1RE1LB_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_370_06 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LD---_0LD1LA_0RF0RC_1LD1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_0RD---_0RD1RA_0LF0LC_1RD1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_370_07 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RC0RF_0LE---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LC0LF_0RE---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_370_08 : ~halts (TM_from_str "1RB1RG_1LC---_1LF0LD_1LE1LC_1RF1LE_1RA0RF_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_370_09 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LB_0RE0RF_0RA1RF_1RA1RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RB_0LE0LF_0LA1LF_1LA1LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_370_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LF_0RB1RF_1LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RF_0LB1LF_1RC0LD_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_370_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_---0LD_1RE1LF_0RF0RE_1LD1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_370_12 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LC1LD_1RD1RE_1LA1LF_1LC0RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RC1RD_1LD1LE_1RA1RF_1RC0LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_370_13 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE1LD_1LD0RF_0RB1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE1RD_1RD0LF_0LB1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_370_14 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_0RE1LF_1RA1RD_1LC0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_0LE1RF_1LA1LD_1RC0LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_370_15 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0RF_1RA1RF_0RD0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_370_16 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA1RG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA1LG_1LC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_370_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE1LD_1LC0LD_0RF---_1RA0RF_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE1RD_1RC0RD_0LF---_1LA0LF_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_370_18 : ~halts (TM_from_str "1RB1RG_1LC1RG_1LD1RC_0LE0LD_1LF---_0RA0RG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LG_1RD1LC_0RE0RD_1RF---_0LA0LG_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_370_19 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1LC_1RA1LE_1LB1LF_1LA---_1LD0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat C G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_370_20 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RB_1LE0LE_0RF0LD_1LA1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LB_1RE0RE_0LF0RD_1RA1LE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
