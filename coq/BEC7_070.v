(* BEC7_070.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 70) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_070_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_0LE1LD_1RA0LF_---1LE_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_070_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_0LE1LD_1RA0LF_---1LE_0LB1RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_070_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LC1LE_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_070_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RE_1LE0RE_0RC0LF_0LG---_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B C [0] [1] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_070_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_1RE1LA_0LF0LC_1LG0LF_1RD0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_070_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LB_0LE1RC_1LF1LD_1LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_070_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LA1LE_0LC0RF_1RB1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_070_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RD1LE_0LC1LA_0LG0RG_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_070_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_0LE1RD_1RB1LC_0LG1RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_070_09 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD0RG_1LE1RD_0LA0LE_0RD1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD0LG_1RE1LD_0RA0RE_0LD1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_070_10 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD---_0RE0LF_0LE0LA_1RG1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD---_0LE0RF_0RE0RA_1LG1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_070_11 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RG_1RE---_1LF1RE_0LA0LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_0LD0LG_1LE---_1RF1LE_0RA0RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_070_12 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD---_1LD1LE_0LA0LF_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_070_13 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RG_1LE1RD_0LA0LE_0RC0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0LG_1RE1LD_0RA0RE_0LC0RB_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_070_14 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD1RC_0LE0LD_1RE0RF_1LD1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1RD1LC_0RE0RD_1LE0LF_1RD1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_070_15 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0LF_0LB0RD_0LC1RG_1LA---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_070_16 : ~halts (TM_from_str "1RB1LB_1RC0LA_0LD0RE_0RF1RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_0RD0LE_0LF1LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_070_17 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD1RE_0LA1LE_1RC0RF_1RG0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD1LE_0RA1RE_1LC0LF_1LG0LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_070_18 : ~halts (TM_from_str "1RB1LC_0LB0LC_1RD0LA_1RE1RG_1RF1RD_1LB0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0RC_1LD0RA_1LE1LG_1LF1LD_1RB0LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_070_19 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LB0RD_0RE---_1RE1LF_1LC1RG_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RB0LD_0LE---_1LE1RF_1RC1LG_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_070_20 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0LG_0RB1LD_1RF0LE_0RF1RB_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_070_21 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_0RE0LC_1RF---_1RE0RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_0LE0RC_1LF---_1LE0LG_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_070_22 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RF_0LA1LE_0LG1LF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_070_23 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0RC_1RB1LE_0LA0LF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_070_24 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RE1RD_1LA0RC_1RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_1LE1LD_1RA0LC_1LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
