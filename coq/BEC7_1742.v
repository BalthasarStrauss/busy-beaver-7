(* BEC7_1742.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1742) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LF_0LA1LF_0LG1LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LG_0LF1LE_1RB---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1742_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RD_0LE0RB_1LG1LF_0LD---_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1742_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LC_0LE1RB_0LF1LD_1LA1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B C [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1742_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RB_0LE0LF_0RC1LD_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_05 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LC1RD_---1RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RC1LD_---1LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_06 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD---_1LE0RF_1RC1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD---_1RE0LF_1LC1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1742_07 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD---_1LB0RA_0LB1RF_1LG0RF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD---_1RB0LA_0RB1LF_1RG0LF_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_08 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA0LD_1RC1LG_1RF1LE_0RB0RF_1RE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_09 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA1LD_0RA0LG_1RF1LE_0RB0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_10 : ~halts (TM_from_str "1RB1LA_1LC0LF_---0LD_1RE1LA_1LB0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_11 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA0LD_1LE1RG_1RF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_12 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA0LD_1RE1LE_0LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_13 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA1LD_0RD0LE_0RF---_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1RD_1LE1RD_0LF0LE_1RG0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1LD_1RE1LD_0RF0RE_1LG0LB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1742_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE0LD_0LC1LC_1LC1RF_1RG---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE0RD_0RC1RC_1RC1LF_1LG---_1RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1742_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RC0LD_0LC1RE_1RF0RB_1LG---_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LC0RD_0RC1LE_1LF0LB_1RG---_0LD1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1742_17 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LF0LD_1LE1RG_0RA0LE_---0RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RF0RD_1RE1LG_0LA0RE_---0LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_18 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RF1LD_0LE0RC_1RA0LG_0LC0LD_---1LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1742_19 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LF0LD_1RE1LG_0RB0RE_1LB0LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_20 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RD1RC_1LE0RD_0LE0LA_0RG1RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1LD1LC_1RE0LD_0RE0RA_0LG1LC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_21 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1LD_1RE0LD_0RE0RB_1LG0LA_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1742_22 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LF1LD_0RD0RB_1RD0LE_---0LG_1RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1742_23 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG1LD_0RB---_1RF0LE_0RF0RB_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1742_24 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE1RB_1RA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.
