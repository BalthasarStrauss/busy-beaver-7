(* BEC7_2070.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2070) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_2070_00 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE0LG_1LA0RC_---1RA_1RB0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2070_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LE0LD_1LE1LB_1LA0RG_1RA0RB_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2070_02 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RD0LC_0LB1RE_0RF1RF_1RB0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_0LD0RC_0RB1LE_0LF1LF_1LB0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2070_03 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RG_0LE---_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2070_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1RE_1LF0LE_0LG0LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2070_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LG_1LB0LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2070_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA---_0RF1RB_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0LC_1RA---_0LF1LB_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2070_07 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RC_0LA1LD_1LF1RD_0LG---_0LB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2070_08 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RC_1RB1LA_0RF1LG_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2070_09 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE1LD_0RB0LA_1LG---_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2070_10 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_1LB1LE_0LF0LG_1LA0LE_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2070_11 : ~halts (TM_from_str "1RB1LF_0LC0RG_1RD1LC_0RE0RD_0LF0RG_1LA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2070_12 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_1LE1RB_1LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_2070_13 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LA0LD_0RE0RA_0LB0LG_1RB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2070_14 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RG_0LD0LE_1LE1RA_0LA0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2070_15 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LA0RG_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2070_16 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD---_1LE0RG_1RG0LF_0LE1LA_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD---_1RE0LG_1LG0RF_0RE1RA_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2070_17 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RA_1LE1RG_1RB0LE_1RF0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LA_1RE1LG_1LB0RE_1LF0LD_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2070_18 : ~halts (TM_from_str "1RB1LF_1LC---_0LC0LD_1RE1RG_0RF1RA_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0RC0RD_1LE1LG_0LF1LA_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2070_19 : ~halts (TM_from_str "1RB1LF_1LC0LF_1LD1LB_1RE---_0LF1LE_1RG0LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2070_20 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RD1LC_0LE0RD_1RC1LB_0LA0LG_---1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_2070_21 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_0RB1RE_0RC0LG_0LD---_1LE1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2070_22 : ~halts (TM_from_str "1RB1LF_1LC1LG_1LD0LB_1RE1LC_1RF0RF_0LA0RE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_2070_23 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA1LG_1LB0RB_1RC0LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2070_24 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD1RC_1LA0LD_0RF---_1RA0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD1LC_1RA0RD_0LF---_1LA0LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
