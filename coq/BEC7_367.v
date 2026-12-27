(* BEC7_367.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 367) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_367_00 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RC_1RE0RG_1LB1RD_1LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LC_1LE0LG_1RB1LD_1RA0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_367_01 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RD_1RE0RG_1LB1RD_1LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LD_1LE0LG_1RB1LD_1RA0RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_367_02 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_367_03 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RG0RD_0LD0RE_0LF---_1LA0LD_0LA1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_367_04 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0RC_1LE1RG_1LA0LE_1LE1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0LC_1RE1LG_1RA0RE_1RE1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_367_05 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RC_0RA0LE_0LA1LE_1LG1RF_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_367_06 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE0RA_1RA1LE_1LA0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_367_07 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_0LF0RB_1LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_367_08 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD---_0LE0RC_0LA0LB_1LA0LG_0LB1RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_367_09 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LF1LA_1RE1LD_0RF0RE_1LG0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_367_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_0LB1LE_1RE0LF_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_367_11 : ~halts (TM_from_str "1RB1LG_1LC---_---1LD_1RE1LD_1RF0RE_0LG1LC_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_367_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_0RE0LE_1RF0RB_1LG1RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_367_13 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD0LC_0RD1RE_1LB0RD_0LA1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_367_14 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LG_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_367_15 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1LB0LC_---0RF_0LG1RC_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1RB0RC_---0LF_0RG1LC_0LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_367_16 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LD1RD_0LA0LE_1RF1LE_0RB0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_367_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RC_---1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_367_18 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RC_0LD0LE_1RF1LE_1RA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LC_0RD0RE_1LF1RE_1LA0LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_367_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0LC1LB_1RF1RE_0RG1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0RC1RB_1LF1LE_0LG1RB_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_367_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RD1RF_1RD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LD1LF_1LD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_367_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1LA_1RB1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1RA_1LB1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_367_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_0LE1LB_0RF0LD_1RA1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_0RE1RB_0LF0RD_1LA1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_367_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0RE1LF_1RF---_1RD1LG_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0LE1RF_1LF---_1LD1RG_1RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_367_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG0RD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
