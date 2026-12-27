(* BEC7_1523.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1523) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1523_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LG1RF_---0LA_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1523_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LG1LE_0RE1LF_0LC0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1523_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RE1LE_0LC1LA_0LG0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1523_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LF1LE_0LC1LE_1RA---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1523_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LG1LE_0LF0RD_1LD0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1523_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LG1LF_0LC---_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1523_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD---_0LE0RB_1RF1LE_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1523_07 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1RG_1RE1RD_1LF0RE_0LF0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA1LG_1LE1LD_1RF0LE_0RF0RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1523_08 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD---_1LD1LE_1RF0LE_0RF1LG_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1523_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD---_0LD1LA_0RA1RF_1LD0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD---_0RD1RA_0LA1LF_1RD0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1523_10 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RC_0LD1LA_1RG0RF_0RG1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LC_0RD1RA_1LG0LF_0LG1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1523_11 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LF_0LD0LA_---0RF_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD0RF_0RD0RA_---0LF_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1523_12 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RG_1LE1RD_0LA0LE_---0RC_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0LG_1RE1LD_0RA0RE_---0LC_0RB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1523_13 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD1RE_1LB1RD_0RF0LA_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RB_1RD1LE_1RB1LD_0LF0RA_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1523_14 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LC1LA_1RE1LD_---1RF_1LC0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LD_0RC1RA_1LE1RD_---1LF_1RC0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1523_15 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE0LG_1LF0LG_1RC1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1523_16 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE1RF_0RA---_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1523_17 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0LE---_1RF0LG_0LG0LC_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1523_18 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0LG_1LE1LC_1RF1LE_0RB0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1523_19 : ~halts (TM_from_str "1RB1LC_0LC0RG_1RA1LD_1LE0LA_1LF---_0LC1LF_1LB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1523_20 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LA1RD_1LE---_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1523_21 : ~halts (TM_from_str "1RB1LC_0RC1RB_0RD1LA_0RE1RG_1LF0RE_0LF1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_0LD1RA_0LE1LG_1RF0LE_0RF1RA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1523_22 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LD_0LE1LD_1RF0LE_0RF1RB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1523_23 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0RG_1LA0LC_1RF1LE_1RD0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1523_24 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_0RE0LC_1RE0RF_1RG0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_0LE0RC_1LE0LF_1LG0LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.
