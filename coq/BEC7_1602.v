(* BEC7_1602.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1602) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1602_00 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RC1LB_1LE---_0LF0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1602_01 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RC_---1LE_1RF1LB_1LA1LF_0LF1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1602_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1LC_0LA0RF_1RC---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1RC_0RA0LF_1LC---_1RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1602_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_0LE0LD_1RE0RB_1LD1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1LG_0RE0RD_1LE0LB_1RD1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1602_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD1LF_1LA1LE_---0LF_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1602_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_1LF1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_1RF1LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1602_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RG_0LA0LE_1RA1RC_---0RG_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1LG_0RA0RE_1LA1LC_---0LG_0LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1602_07 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD---_0LA1LE_1LA0RF_1RE1RF_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD---_0RA1RE_1RA0LF_1LE1LF_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1602_08 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RF_1LA0RG_0LA1LD_1RB---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD1LF_1RA0LG_0RA1RD_1LB---_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1602_09 : ~halts (TM_from_str "1RB0LE_0LC1LA_1LD1LC_0RB0RD_1RF0LG_1RD1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1602_10 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB0RD_1LF0LG_---1RA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1602_11 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LA0RF_0LG1LE_0LA1LB_1RC1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1RA0LF_0RG1RE_0RA1RB_1LC1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1602_12 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1LA0RG_0LA1LE_1RC1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1RA0LG_0RA1RE_1LC1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1602_13 : ~halts (TM_from_str "1RB0LE_1LC---_1RF1LD_0RA1LD_0LC1LF_1RG1LE_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1602_14 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_0LC1LB_0RB1RF_1RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_0RC1RB_0LB1LF_1LB1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1602_15 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LE0LD_0RB1RF_1LA0LB_0RG1RA_---0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1602_16 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RA---_0LF1LA_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1602_17 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_1LE1RD_0RC0LE_1LA0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LF_1RE1LD_0LC0RE_1RA0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1602_18 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LF_1LA1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1602_19 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RB1LE_1RG1LF_0RA---_0LG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1602_20 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE1LF_1LF1LA_0LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1602_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1RE0LG_1LF1LA_0LA1LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1602_22 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RF0RD_0RE---_1LA1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LF0LD_0LE---_1RA1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1602_23 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_1RE1LD_0LC0RE_1RD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1602_24 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0RE1LA_1LB0RE_1RE0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.
