(* BEC7_814.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 814) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_814_00 : ~halts (TM_from_str "1RB0LF_1RC1LA_0LD0RF_1LF1RE_0RD0RG_0LA1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0RD0LF_1RF1LE_0LD0LG_0RA1RB_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_814_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LB_1LG1LB_---1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_814_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_814_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1LE1LA_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_814_04 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LC1LD_1LA0RE_1RD1RE_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RC1RD_1RA0LE_1LD1LE_0RG1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_814_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD---_1RE1RD_1LA0RD_0LB1LE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD---_1LE1LD_1RA0LD_0RB1RE_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_814_06 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB1RA_1LC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_814_07 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LA0LB_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_814_08 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LC0LD_1RA0LF_1RB0LE_---1LD_1RA1LA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_814_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LE1LB_1LA---_0RB1RA_1LA1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_814_10 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD0LC_0LE0RF_0RA1LB_1RB1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD0RC_0RE0LF_0LA1RB_1LB1LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_814_11 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LB1LD_1LA0RE_1RD1RF_---1RD_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_0RB1RD_1RA0LE_1LD1LF_---1LD_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_814_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_0LF0LE_1LA0LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_814_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LB_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_814_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_814_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1RE_0LE1RF_1LA0LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_814_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LF0RD_0LA1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_814_17 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RE---_1LF1LE_1RG0LF_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_814_18 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LE1LD_0LC0LG_1RA1LE_0LF0RE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_814_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG1LD_1LE0LF_0LF0LD_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_814_20 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LG1LD_0LE0LF_0LF---_0RC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_814_21 : ~halts (TM_from_str "1RB0RA_0RC---_0LD0LA_1LE0LC_1LG0LF_0LD0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_814_22 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LG0LF_0LD1RF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_814_23 : ~halts (TM_from_str "1RB0RA_0RC0LB_0LD1LG_1LE---_1RG0LF_0LB0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_814_24 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1RC1LE_1RG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
