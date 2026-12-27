(* BEC7_1968.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1968) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1968_00 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_0LG1RD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_0RG1LD_1RB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1968_01 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_0LB1RE_1RF0RG_1LA0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LD0RC_0RB1LE_1LF0LG_1RA0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1968_02 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD1RA_1LE0LD_1LB1LC_1RG1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD1LA_1RE0RD_1RB1RC_1LG1LA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1968_03 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1968_04 : ~halts (TM_from_str "1RB0RC_0RC0LB_1RD1RG_0LD1LE_0LF0RE_1LB1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RB_1LD1LG_0RD1RE_0RF0LE_1RB1LF_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1968_05 : ~halts (TM_from_str "1RB0RC_1LA---_1LD0LC_1RE1LC_1RF0RE_1RG1RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1968_06 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_0LD1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_0RD1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1968_07 : ~halts (TM_from_str "1RB0RC_1RC0RB_0LD1LF_1LG1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1968_08 : ~halts (TM_from_str "1RB0RC_1RC0RD_0LD0RA_0LF1LE_1LF1LC_1LB0RG_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1968_09 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_0RD0LE_0LF1LC_1LB---_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1968_10 : ~halts (TM_from_str "1RB0RD_1LC---_0RD1RC_1LE0RG_1LF1LE_1RD0LF_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0LD1LC_1RE0LG_1RF1RE_1LD0RF_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1968_11 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LE1LA_1RC1RB_1LD1LF_0RB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LD_1RE1RA_1LC1LB_1RD1RF_0LB0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1968_12 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LD0RB_1RF0LE_0LD1RC_1RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RA_1RD0LB_1LF0RE_0RD1LC_1LG0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1968_13 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA0RD_0RA1LA_1LB0LF_1LG1LC_0RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1968_14 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LE_1LF0RF_0LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1968_15 : ~halts (TM_from_str "1RB0RD_1RC1RD_0LA---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_0RA---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1968_16 : ~halts (TM_from_str "1RB0RD_1RC1RD_0RD---_1LE0RB_1LF1RE_0RG0LF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_0LD---_1RE0LB_1RF1LE_0LG0RF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1968_17 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RF0RF_1RG1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LF0LF_1LG1LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1968_18 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD0RG_0RA1RE_1LF1RE_0LD0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD0LG_0LA1LE_1RF1LE_0RD0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1968_19 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE1LD_0LC0LF_0RA0LF_0LG0LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1968_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RE0LA_0RF---_0RB1RG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LE0RA_0LF---_0LB1LG_1LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1968_21 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1LB0LD_0LG0RF_1LA0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_1RB0RD_0RG0LF_1RA0LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1968_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1RC1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1LC1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1968_23 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF1RF_1RG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF1LF_1LG0LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1968_24 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF1RG_1RD---_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF1LG_1LD---_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
