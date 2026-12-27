(* BEC7_544.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 544) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_544_00 : ~halts (TM_from_str "1RB0RG_0LC---_1RF1RD_1LE0RD_0LE0LC_1RA1RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LF1LD_1RE0LD_0RE0RC_1LA1LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_544_01 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD1RE_1LE1RA_1LF0RC_0LB---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD1LE_1RE1LA_1RF0LC_0RB---_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_544_02 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA1RC_1RE---_0LF1RG_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA1LC_1LE---_0RF1LG_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_544_03 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_1LE0RB_1RB0LE_1LD1RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_1RE0LB_1LB0RE_1RD1LA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_544_04 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RD1LB_---1RE_1RF1RD_1LC0LG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0LD1RB_---1LE_1LF1LD_1RC0RG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_544_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_0LC0RE_1LF---_1LD1RD_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_0RC0LE_1RF---_1RD1LD_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_544_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_0LC0LF_1RF---_0RA1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LE0RD_0RC0RF_1LF---_0LA1LG_0LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_544_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_0RE0LB_1RF---_0RG0RD_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_0LE0RB_1LF---_0LG0LD_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_544_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF0LF_1LF0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF0RF_1RF0LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_544_09 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB1RE_1RA1RF_0RA1LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB1LE_1LA1LF_0LA1RD_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_544_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_1LC0LD_1LF1RC_1RA---_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_1RC0RD_1RF1LC_1LA---_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_544_11 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LB1RE_---0RF_1RB0RG_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LB0LG_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_544_12 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_1RE0LC_1RF0LF_0RA0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_1LE0RC_1LF0RF_0LA0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_544_13 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LE1RD_0RA1LE_1LF1RE_0RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LC_0RE1LD_0LA1RE_1RF1LE_0LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_544_14 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RC_0LD1LE_1RF0LE_1LA1RA_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LC_0RD1RE_1LF0RE_1RA1LA_1LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_544_15 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RF_1LE1RD_0RF0LE_0LC1RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LF_1RE1LD_0LF0RE_0RC1LA_0LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_544_16 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RB_0LE0LB_1RD1LF_1LE0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LB_0RE0RB_1LD1RF_1RE0RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_544_17 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RC_0LD0LE_1RF1RC_1RA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LC_0RD0RE_1LF1LC_1LA---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_544_18 : ~halts (TM_from_str "1RB0RG_1RC1LC_0RD0LC_1RE---_1LF1RA_1LB1LA_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RC_0LD0RC_1LE---_1RF1LA_1RB1RA_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_544_19 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_544_20 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_1LF1LE_1RC0LE_0RC1RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LF_1RF1RE_1LC0RE_0LC1LA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_544_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RA1RE_1LD1LF_---0LG_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_544_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE1LG_1LF1LA_1LD0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_544_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_0LF0LG_1RA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_544_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_1LF0LG_1RC0RC_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
