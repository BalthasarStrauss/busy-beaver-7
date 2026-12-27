(* BEC7_2123.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2123) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2123_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1LB0LF_---1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2123_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RB0LE_1LC0LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_---1LE_------") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_1LF1LE_1RG---_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1LA---_------") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LD_0LE0RB_1LG1LF_1LD---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2123_06 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC1LD_0RE1LA_0RF1RD_0LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC1RD_0LE1RA_0LF1LD_0RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2123_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_---1LD_1LE1RD_0RF0LE_1RG1RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_---1RD_1RE1LD_0LF0RE_1LG1LA_0RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2123_08 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1RB0LG_1RF0LE_0RF0RB_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RA_1LA0LF_1LE---_------") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2123_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RA_1LA1LF_0RF0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2123_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RE0LD_1LF---_1LA0LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2123_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0RE1LE_0LG1LF_1LG---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LF0LF_0RC0LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2123_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1RG1LE_0LG1LF_0RB---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2123_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1RA1LE_0LC0RF_0RG0LB_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_0LG1RC_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RC_1LF---_0LG1LA_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD0RG_1LE0LF_---1RF_1RG1LD_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_19 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LC1RD_---1LE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RC1LD_---1RE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_20 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1RF_0LE---_0LE0LA_1RG1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD1LF_0RE---_0RE0RA_1LG1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2123_21 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LG_1LE1RD_0LA0LE_---0RC_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0RG_1RE1LD_0RA0RE_---0LC_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2123_22 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD0RB_1LE---_1LF0LB_1RG0LF_0LA1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2123_23 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD0LG_1RE---_1RF0RG_1LA0RB_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LB_0LD0RG_1LE---_1LF0LG_1RA0LB_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C G [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2123_24 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA1RA_0LG1LF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
