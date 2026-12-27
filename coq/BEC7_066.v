(* BEC7_066.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 66) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_066_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_1RF1LE_1LA0LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_066_01 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA0LF_0RF1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_066_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0RC_---1LF_0LA1LE_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_066_03 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LD_1LF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_066_04 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1LE_0LE---_1RF0LG_1RC1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_066_05 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1RC_1LG1LE_0LF---_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_066_06 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB0LE_1LF1RE_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_066_07 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1RB0LF_1LC0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_066_08 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RG1LF_1RD0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_066_09 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LB_1LE0LG_1RF1LC_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_066_10 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD1LG_1LE0LD_1LF1LC_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_066_11 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LB_1LE0LC_1LF1LC_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_066_12 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LD_1LF1LC_1RA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_066_13 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RE_1RF---_1LG0RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_066_14 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_0RG---_0LE1RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_066_15 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB0RG_1RA1LE_0LB0LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_066_16 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_0LF0LC_1LF0RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_066_17 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1LE1LB_1RA0LB_1RE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_0RF0RD_1RE1RB_1LA0RB_1LE0RG_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_066_18 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LG1LD_0LE---_1RA1LE_1LB0RF_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_066_19 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RE0LD_1LB0LF_1RA1LE_0LG0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_066_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_0RF1LC_0LE1LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_066_21 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LC0LD_1LE0LG_1RA1LD_1LE0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_066_22 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LC1LD_1LF0LE_0LB0RF_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_066_23 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1RE_1LE1RD_0RF0LE_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD1LE_1RE1LD_0LF0RE_0RD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_066_24 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD---_1RE1LD_1LG1LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
