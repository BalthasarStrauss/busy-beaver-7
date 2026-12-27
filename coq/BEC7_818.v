(* BEC7_818.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 818) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1000 *)
Lemma bec7_818_00 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0RG_1LA0LD_1RA0LE_0RE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0LG_1RA0RD_1LA0RE_0LE0RB_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1;0;0;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_818_01 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RC_0LD1RE_0LF1RA_1RD1LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LC_0RD1LE_0RF1LA_1LD1RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_818_02 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RE_1LB0RG_0LB1RF_0RA---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LE_1RB0LG_0RB1LF_0LA---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_818_03 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LB_1RE0RC_1LF0RA_0LB1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RB_1LE0LC_1RF0LA_0RB1RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_818_04 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RF_1RB0LE_1RB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LF_1LB0RE_1LB0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_818_05 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1RC_1RE0LD_0LF1RA_0LB0RG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD1LC_1LE0RD_0RF1LA_0RB0LG_0LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_818_06 : ~halts (TM_from_str "1RB0RG_1LC0LA_1LD1RC_1LE0LD_0RE1RF_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_1RD1LC_1RE0RD_0LE1LF_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_818_07 : ~halts (TM_from_str "1RB0RG_1LC1LD_0RD0LC_0LE1RF_1LC1RE_0RA1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_0LD0RC_0RE1LF_1RC1LE_0LA1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_818_08 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1LB_1RA1RF_0RE1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1RB_1LA1LF_0LE1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_818_09 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_0LE1RE_0RA1LF_0RD0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_0RE1LE_0LA1RF_0LD0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_818_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1LD0RF_1RB0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1RD0LF_1LB0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_818_11 : ~halts (TM_from_str "1RB0RG_1RC---_1LC1LD_1LF1LE_0RC0LB_1RA0LD_0RA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_818_12 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0LE_1RF0RC_1LB1LC_0RD1RA_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_818_13 : ~halts (TM_from_str "1RB1LA_0LA0RC_0LD0LC_1RE1LC_0RF---_1RG0RE_1RB1RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F E [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_818_14 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_0RE1RD_1LF1RE_0LG0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_0LE1LD_1RF1LE_0RG0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_818_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_0LF0LE_1RA1LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_818_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LG_1LF0LE_1RC0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_818_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE0LD_0LE1LF_1LG1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_818_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RD1LD_0LE0LF_1RA---_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_818_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1LA0LF_1LG1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_818_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LB1LD_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_818_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LB1LF_1RA0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_818_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RA1LF_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_818_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RD0RB_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_818_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE1LF_1RA0LG_0LE0RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.
