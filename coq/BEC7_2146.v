(* BEC7_2146.v — 22 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2146) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2146_00 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_0RF0LE_1RF1LE_---1RG_1LG0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2146_01 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1LF_1LE0RD_0LB1LE_1RE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2146_02 : ~halts (TM_from_str "1RB---_1RC1LG_0LC1LD_0LF1RE_1RC0RE_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2146_03 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0RC_0RB1LE_0LF0LD_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2146_04 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RC_0RD1RE_0LE1LF_0LG1LB_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2146_05 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RC_0LD0LE_1RF1LE_1RG0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LG0LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2146_06 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_1RC1RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_1LC1LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2146_07 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RE_1LB1RD_1LF---_0LF0LB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0LD1LE_1RB1LD_1RF---_0RF0RB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2146_08 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RE_1LB1RD_1RF---_0LF0LB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0LD1LE_1RB1LD_1LF---_0RF0RB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2146_09 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1LE---_1RA1LE_0LC0RE_------") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2146_10 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0LC0RE_------") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2146_11 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1LF---_1RA1LF_------") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2146_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0LB0RE_------") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2146_13 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LC_1RA1RF_0RA---_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LA1LF_0LA---_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2146_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA1LC_1RA---_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA1RC_1LA---_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2146_15 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LD0RA_---1RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RD0LA_---1LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2146_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF---_1RB1LE_------") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2146_17 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD1RC_1LE1RD_0LA0LE_---0RC_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD1LC_1RE1LD_0RA0RE_---0LC_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_2146_18 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_0LD---_------") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2146_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LA0LF_---1LE_------") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2146_20 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LA0LF_---1LD_------") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2146_21 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_---0RF_1RC0RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_---0LF_1LC0LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
