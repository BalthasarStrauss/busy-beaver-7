(* BEC7_035.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 35) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_035_00 : ~halts (TM_from_str "1RB0LF_0LC1RD_0LC1LA_1RE0RE_1LF1RE_---1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LD_0RC1RA_1LE0LE_1RF1LE_---1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_035_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_0RE0LA_1LG1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_035_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LG1LF_1LA---_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_035_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LD0LA_1LG1LA_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_035_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1LE1RD_0LA0LE_1LA0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LB_1RE1LD_0RA0RE_1RA0LB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_035_05 : ~halts (TM_from_str "1RB0LG_0LC1LG_0RD0LB_1RE---_0LF0RE_0RD1RA_1LB0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_035_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_0LD---_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_035_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LB_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_035_08 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE0RD_1LF---_0LA1LA_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_035_09 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1RE0LE_1RA1LE_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_035_10 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LE1LD_0LC0LD_1LF0RG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_035_11 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0LE0LB_0RE1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_035_12 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF---_1RE0LG_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_035_13 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LG1LD_0LE0LF_0LF---_0RC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_035_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG1LD_1RE0LF_0RB1LF_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_035_15 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LF_1RC0LE_1LD1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_035_16 : ~halts (TM_from_str "1RB0RA_0RC1LC_0LD0RG_1LE0LC_1RF1LC_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_035_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RD_0RB1LE_1LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_035_18 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_1RE1LE_0RB---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_035_19 : ~halts (TM_from_str "1RB0RB_0LC0RA_0LD1LC_1RA1RE_1LE1LF_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_035_20 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_1RA0RF_1RA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_1LA0LF_1LA1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_035_21 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_0RD0LE_0LG1LF_1LD---_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_035_22 : ~halts (TM_from_str "1RB0RD_0LC0LG_1LE1LD_1LB1RF_1RF1LE_0RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_035_23 : ~halts (TM_from_str "1RB0RD_0RC0RD_1LA1RG_1LE0RD_0LE0LF_1RA0RC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LD_1RA1LG_1RE0LD_0RE0RF_1LA0LC_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_035_24 : ~halts (TM_from_str "1RB0RE_0RC0LA_0RD0LC_1LA1RA_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_0LD0RC_1RA1LA_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
