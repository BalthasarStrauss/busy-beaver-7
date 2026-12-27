(* BEC7_1402.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1402) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1402_00 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_1RB1LE_0LG0LF_1LD0LA_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1402_01 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD1RE_1LA1RC_1RD0RE_0LF1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD1LE_1RA1LC_1LD0LE_0RF1RG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1402_02 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LD1LA_1RE1LD_0RF0RE_1LA1RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1402_03 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD0LE_1LC1LD_0RF1LE_0LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1402_04 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE0LF_1RF1LD_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1402_05 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RD1LC_1RE0RD_0LE1LF_0LG1RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1402_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1RE---_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1LE---_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1402_07 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_0RE0RD_0LF0LA_1LA0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=10 *)
Lemma bec7_1402_08 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG1RD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG1LD_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1402_09 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA0LD_1LE1LD_1RF0LE_0RF0RB_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1402_10 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1LC_0LE0RD_0RF1LF_0LB0LG_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1402_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LG1RE_1LF0LD_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1402_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_---1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1402_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RB_0RB1LE_1LF1LC_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1402_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RF_1LA1LE_0LC0LC_0LE1LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1402_15 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RF_1LA1LE_0LC0LC_0LE0RB_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1402_16 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD0RC_0RE1LB_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1LD0LC_0LE1RB_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1402_17 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LE_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1402_18 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LE1LD_0LB0RB_1LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1402_19 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF1LD_0LE0LC_0LC---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1402_20 : ~halts (TM_from_str "1RB1RA_0LC1RD_1RA1LB_0RA1LE_1RF0LE_0RF0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1402_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_0RE1RF_1LA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_0LE1LF_1RA1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1402_22 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0RF0RA_1LG0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0LF0LA_1RG0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1402_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA0RF_0RG1RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA0LF_0LG1LA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1402_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LF1RF_1RG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RF1LF_1LG0LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
