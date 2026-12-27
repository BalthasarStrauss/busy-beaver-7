(* BEC7_1645.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1645) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1645_00 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_0LG1LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1645_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE1LD_0LB1LG_1LA0RB_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1645_02 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LF0RE_1LG---_1RC0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1645_03 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LB1RD_1LA1LE_0LF1LD_1LD---_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1645_04 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RA1RD_1LA1LD_1LF1LD_0LB---_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1645_05 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LF_1LA1LE_1RC1LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_1645_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_0LD0RG_1RE1RA_1LF0RA_1LA0LF_1LD---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1645_07 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LE1RF_1RB0LA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RE1LF_1LB0RA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1645_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LE0RA_1RB0LA_---1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RE0LA_1LB0RA_---1LG_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1645_09 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1LD_0LB0RG_1RF1LE_0RA0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1645_10 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LC1LD_0RD1RE_0RF0LE_1LA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RC1RD_0LD1LE_0LF0RE_1RA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1645_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1RE1RG_1LA1LE_0RB1RA_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1645_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1RD_1RC0RD_0LB0LA_0RE1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA1LD_1LC0LD_0RB0RA_0LE1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1645_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RE1LD_1RE1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1645_14 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LE0LD_0RB0RD_1LF---_1LA0LC_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1645_15 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RE0LD_1LB0LD_0LG0RF_0RA1RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1LE0RD_1RB0RD_0RG0LF_0LA1LC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1645_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RE_1RA1LD_1RG0RF_0LC0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LE_1LA1RD_1LG0LF_0RC0LB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1645_17 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB0RE_1LF1LG_1LA0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1645_18 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD1RB_0LE0LD_1RE0RB_0RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD1LB_0RE0RD_1LE0LB_0LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1645_19 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LF_1LA0RC_0LA1LD_0RB---_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RF_1RA0LC_0RA1RD_0LB---_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1645_20 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1RA1LE_0LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1645_21 : ~halts (TM_from_str "1RB0LF_1LB0LC_0RD---_1RE0RC_1RF1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_0LD---_1LE0LC_1LF1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1645_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_1RB1LB_0RB1RA_1LA1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1645_23 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LC_1RE1LA_1RA---_1LA1LD_0RB0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1645_24 : ~halts (TM_from_str "1RB0LF_1LC1LE_1LE0LD_0LC---_0RF1RG_1LB0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1RE0RD_0RC---_0LF1LG_1RB0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.
