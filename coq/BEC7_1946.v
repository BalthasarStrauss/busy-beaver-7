(* BEC7_1946.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1946) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1946_00 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LD_1RA1LC_0LG1LF_---0LE_1LC1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1946_01 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0RE_1LE1RD_0LF0LE_0RA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD0LE_1RE1LD_0RF0RE_0LA0RD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1946_02 : ~halts (TM_from_str "1RB0RB_1LB1LC_0LD1LE_0LE---_1RF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1946_03 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD1RC_0RE0LD_1LC1RA_1RG1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD1LC_0LE0RD_1RC1LA_1LG1LB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1946_04 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF0RD_1LE1RD_0LC0LE_1RA1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF0LD_1RE1LD_0RC0RE_1LA1LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1946_05 : ~halts (TM_from_str "1RB0RB_1RC---_1LD1RA_0RE1RD_1LF0RD_0LG0LA_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD1LA_0LE1LD_1RF0LD_0RG0RA_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1946_06 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LF_0RG1LE_0LE0LF_1LD1LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0RF_0LG1RE_0RE0RF_1RD1RG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1946_07 : ~halts (TM_from_str "1RB0RC_0LC1LE_1RA1RD_0LE1RG_1LF1RE_0RD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1LA1LD_0RE1LG_1RF1LE_0LD0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1946_08 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD0LC_0RE1LG_1RF1RD_1RB---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD0RC_0LE1RG_1LF1LD_1LB---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1946_09 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD1RC_0LE0LD_1RE0RF_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD1LC_0RE0RD_1LE0LF_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1946_10 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_1LE1RG_0LF0LE_0RG1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0LD_1RE1LG_0RF0RE_0LG1LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1946_11 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LE1LD_1LB1RF_1RF0LE_0RF0RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1946_12 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RC1LB_1LE0RA_0RF0LG_---0LD_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1946_13 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RF1LA_1LE0RD_0LE1LA_1RG---_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LF1RA_1RE0LD_0RE1RA_1LG---_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1946_14 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LB_1LF0RF_1LG0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1946_15 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LA1RC_1LE1RD_1LA0LE_0RC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_0RA1LC_1RE1LD_1RA0RE_0LC1LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1946_16 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE1LF_1RA0RA_1LG0LE_---1RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1946_17 : ~halts (TM_from_str "1RB0RE_0LC0RB_1LE1LD_1LA0LF_1RA1LG_0RC0LD_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1946_18 : ~halts (TM_from_str "1RB0RE_0RC0LF_1RD0RD_1LE0LA_1RG1LF_0LB---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1LD0LD_1RE0RA_1LG1RF_0RB---_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1946_19 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD---_1RA1LD_1RF1RE_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RD_1RD---_1LA1RD_1LF1LE_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1946_20 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RF_1LE1RB_1RB0LE_---1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LF_1RE1LB_1LB0RE_---1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1946_21 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RF_1LE1RE_1RB0LE_---1RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LF_1RE1LE_1LB0RE_---1LG_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1946_22 : ~halts (TM_from_str "1RB0RE_0RC1RC_1LD0LC_0RB1RA_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LC_1RD0RC_0LB1LA_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1946_23 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LC0LD_1LE1LF_1RA---_1RG0LD_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0RC0RD_1RE1RF_1LA---_1LG0RD_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1946_24 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RE0LD_0LC0LG_0RF---_1RA0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LE0RD_0RC0RG_0LF---_1LA0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
