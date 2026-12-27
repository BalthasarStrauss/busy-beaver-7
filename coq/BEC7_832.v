(* BEC7_832.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 832) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=010 *)
Lemma bec7_832_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0RD_0RB0LB_1LF---_1LD1LG_1LE1RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat E A A [1;1] [0;0] [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_832_01 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LC1LD_1RF1LE_0LB---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_832_02 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0RB_0RG0LE_0LD0LF_1LC---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD0LB_0LG0RE_0RD0RF_1RC---_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_832_03 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD0LE_1LD1RE_1RB1LF_1LE1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_0LD0RE_1RD1LE_1LB1RF_1RE1LC_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C E (@nil Sym) (@nil Sym) [1;1;0;0] [0;1;0;0] [1;1;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_832_04 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD---_0LE1LD_1LF0LD_1RA1LG_1LF0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_832_05 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LE_0LE0LC_1LF1LC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_832_06 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RF_1LE1RD_0RC0LE_1LE0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LF_1RE1LD_0LC0RE_1RE0LB_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_832_07 : ~halts (TM_from_str "1RB0RB_0LC0RA_1RE1LD_1LE1LC_1RF1RG_1LC1RB_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_832_08 : ~halts (TM_from_str "1RB0RB_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LA1LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_832_09 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD---_1LE1RA_1LF1RE_0RD0LF_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LG_1RD---_1RE1LA_1RF1LE_0LD0RF_0RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_832_10 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA1LE_0RF0LA_1LG0LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_832_11 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RE0LD_0LC1LD_1RF---_1RG1RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1LE0RD_0RC1RD_1LF---_1LG1LA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_832_12 : ~halts (TM_from_str "1RB0RB_1RC1RB_0RD1RG_1LE0RD_0LE0LF_1RA1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_0LD1LG_1RE0LD_0RE0RF_1LA1RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_832_13 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RD1LC_1RE0RD_1LF1LA_1LC0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_832_14 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_1RA0RF_0LC1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_1LA0LF_0RC1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_832_15 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD0RB_1RF0LE_0LD1LC_1RG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RG_1RD0LB_1LF0RE_0RD1RC_1LG0LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_832_16 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_0RE0RF_1LF1LE_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_0LE0LF_1RF1RE_1LB0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_832_17 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LE0LD_1RA1LF_0RB0LD_0LG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_832_18 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LC_0RE0LA_0RF1RD_1LA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RC_0LE0RA_0LF1LD_1RA1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_832_19 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LE_1LF0RF_1LG0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_832_20 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_---1LE_1RC0LE_0RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_---1RE_1LC0RE_0LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_832_21 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD1RF_0RG1LE_0LF0LE_0RA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD1LF_0LG1RE_0RF0RE_0LA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_832_22 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0LC_1RA1LC_1RF0RE_1LB1RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_832_23 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1LA_0LG1LB_1RF0LE_0RF0RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_832_24 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LC1LD_1RA1RB_1LF1RE_0RC0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RC1RD_1LA1LB_1RF1LE_0LC0RC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
