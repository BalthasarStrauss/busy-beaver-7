(* BEC7_957.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 957) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_957_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0RB_0LE1LA_1LG1LF_1LD---_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_957_01 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LA0LB_0LE1LA_1RF---_1RG0RG_1RB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_957_02 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LE1LA_1LB0LD_1RF0RE_0RG1RE_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_957_03 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RG_1RE0LA_1LF1RE_0LA0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LG_1LE0RA_1RF1LE_0RA0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_957_04 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LD0RG_---1RE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_957_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RF_1LA0LE_1RB1LF_1LG0LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_957_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_0RF0LF_1RF1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_957_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LB0LF_0RB1LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_957_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1RF0LG_0LA1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_957_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_957_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RA0LE_1LF1LG_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_957_11 : ~halts (TM_from_str "1RB1LE_0LC1RG_1LD1LC_0LE---_0LF0LE_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_957_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_0LA0RD_1LF0RF_1RC0LG_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_957_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA0RB_1RA1RE_0LA1LF_0RA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_957_14 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD1RG_1LE---_1LA1LF_0LC0LG_0LA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E G C [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_957_15 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LE1RD_1RC0RC_1LA0LE_0RG0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RE1LD_1LC0LC_1RA0RE_0LG0LD_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_957_16 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LC1LD_0RA1RF_1RD---_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0RC1RD_0LA1LF_1LD---_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_957_17 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_0LA1LB_1RC0LE_0RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_0RA1RB_1LC0RE_0LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_957_18 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_957_19 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_957_20 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LA0LE_1LG1LA_1LA0RD_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_957_21 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RG_1LE0RD_0LE0LA_1RF1RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LG_1RE0LD_0RE0RA_1LF1LB_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_957_22 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RE1RD_1RC0RG_1LF0RE_0LF0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1LC_0LE1LD_1LC0LG_1RF0LE_0RF0RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=01 d1=01 *)
Lemma bec7_957_23 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0LC0RG_1LA0RD_1RF0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0RC0LG_1RA0LD_1LF0LB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_957_24 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_0LB1RE_1RF0RG_1LE0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_0RB1LE_1LF0LG_1RE0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
