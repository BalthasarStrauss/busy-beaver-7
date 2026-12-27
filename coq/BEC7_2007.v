(* BEC7_2007.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2007) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2007_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_0LD1RE_1LA1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_0RD1LE_1RA1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2007_01 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1LA_1RA1LE_1RB0LE_0RG1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_0RD1RA_1LA1RE_1LB0RE_0LG1LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2007_02 : ~halts (TM_from_str "1RB0RG_0RC0RC_1RD1LF_1LE1RD_0LF0LE_0RA1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LC_1LD1RF_1RE1LD_0RF0RE_0LA1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2007_03 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA1RC_1RE---_0LE0LF_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA1LC_1LE---_0RE0RF_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2007_04 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RF_1LE1RG_1LB0LE_1RA---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD1LF_1RE1LG_1RB0RE_1LA---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2007_05 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_1RF0LE_0RC---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_1LF0RE_0LC---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2007_06 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_1LE0LF_0RD0LE_1RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_1RE0RF_0LD0RE_1LB1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2007_07 : ~halts (TM_from_str "1RB0RG_1LC---_0RE1LD_1LC0LD_1RF1RE_1LC0LG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LE1RD_1RC0RD_1LF1LE_1RC0RG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2007_08 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LE0RD_0RC1RC_0LE1LF_1LA1RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RE0LD_0LC1LC_0RE1RF_1RA1LA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2007_09 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RD0LC_1LE1RD_1LC1RF_1RA0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_0LD0RC_1RE1LD_1RC1LF_1LA0LA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2007_10 : ~halts (TM_from_str "1RB0RG_1LC0RG_0LE1RD_0RA1RE_1LF1RE_0RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_0RE1LD_0LA1LE_1RF1LE_0LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2007_11 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_1RE0LF_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_1LE0RF_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2007_12 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0RF_---1RF_0RA0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0LF_---1LF_0LA0RA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2007_13 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LG1LA_---1RE_1RF0RA_0RB1RF_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RG1RA_---1LE_1LF0LA_0LB1LF_1LF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2007_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0RF0RA_1LC1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0LF0LA_1RC1RC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2007_15 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LD0RG_1LB0LE_1RF1LF_0LB0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_2007_16 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD1LF_0RA1LE_1RB0LE_1LC0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD1RF_0LA1RE_1LB0RE_1RC0LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2007_17 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_1RE---_1LF0RE_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LG_1LE---_1RF0LE_0RF0RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2007_18 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RD_0RE1RD_1LF1RE_0LG0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LD_0LE1LD_1RF1LE_0RG0RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2007_19 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RF_1RE---_0RF1RE_1LG0RE_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LF_1LE---_0LF1LE_1RG0LE_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2007_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RC_1LF0LE_1LG1RC_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2007_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RC_1LF0LG_1LA1RC_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2007_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1LE1LF_0RF0RA_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2007_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE1LF_1RB1RA_1RE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2007_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RD1LD_0LE0LG_1RF---_1RB1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
