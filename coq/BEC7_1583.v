(* BEC7_1583.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1583) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1583_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RB_1LB0RF_0LD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LB_1RB0LF_0RD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1583_01 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_1LG0LF_1LF0LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1583_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE0LG_1LC0LE_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1583_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RE1LD_0LB0LG_1RA1LE_---0LE_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1583_04 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LF0LD_1LE0RF_1LC0LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1583_05 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LF1LD_0LE0LF_0LC---_1RA1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1583_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LE_1LC0LD_1RA1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1583_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LB0LG_1LF0LF_1RA1LE_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1583_08 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LD0LC_0LE1LG_1RE0RF_1LD1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LB_0RD0RC_0RE1RG_1LE0LF_1RD1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1583_09 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LF1LD_0LE0LG_1LC0LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1583_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LE1LD_0LC0LF_0RD1LC_1RA1LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1583_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_1RC0LE_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1583_12 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LD0RA_1LB0LE_0RG1LF_0LG---_0LC1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_1583_13 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD---_0LE1LD_1LF0LE_1LG1LE_1LA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1583_14 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_0RF1LE_1LD0LE_1LA0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LD_0LF1RE_1RD0RE_1RA0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1583_15 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD---_1RE1RD_1LF0RA_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LE_1LD---_1LE1LD_1RF0LA_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1583_16 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE---_1LF0LG_1RC1LE_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1583_17 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LF1LD_1LE---_0LB0LG_1RB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1583_18 : ~halts (TM_from_str "1RB0RB_0LC1RB_1RF0RD_1LE1RD_1LC0LE_---1RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LB_1LF0LD_1RE1LD_1RC0RE_---1LG_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1583_19 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LA_1LE1RC_1RA0LF_1LD0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD0RA_1RE1LC_1LA0RF_1RD0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1583_20 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LG0LD_0RE0LC_1RF0LG_---0RC_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RG0RD_0LE0RC_1LF0RG_---0LC_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1583_21 : ~halts (TM_from_str "1RB0RB_1LC1RB_---1RD_1RA0LE_1RC0RF_1LG1RF_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_---1LD_1LA0RE_1LC0LF_1RG1LF_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1583_22 : ~halts (TM_from_str "1RB0RB_1LC1RB_---1RD_1RA1LE_0LE1LF_1RC1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_---1LD_1LA1RE_0RE1RF_1LC1LG_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1583_23 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RA_1LF1RE_0RC1RE_0RG0LF_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD0LA_1RF1LE_0LC1LE_0LG0RF_0RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1583_24 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD1LA_1LE0RD_0LE0LF_1RA1RC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LG_0LD1RA_1RE0LD_0RE0RF_1LA1LC_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
