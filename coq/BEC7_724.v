(* BEC7_724.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 724) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_724_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RG_1RF0RD_0LF1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LG_1LF0LD_0RF1RB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_724_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE---_1LC0LF_0LB1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_724_02 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_0LE1RF_1RC---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_724_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LG1LD_0LE---_1RA1LE_1LB0RB_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_724_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RG1LD_1RE0LF_---1LD_1LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_724_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE0LD_1LF1LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_724_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LG_1LC0LE_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_724_07 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LF1LD_0LE0LG_1LC---_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_724_08 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LF0LD_0RE1LG_0LC0RA_1RE1LC_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_724_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RE0LD_1LB0LD_---0RF_1RB1RC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1LE0RD_1RB0RD_---0LF_1LB1LC_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_724_10 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0RA_1RE1LD_1LG0LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_724_11 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RB_1LF0LE_---0LC_1RA1LF_1RD1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_724_12 : ~halts (TM_from_str "1RB0RA_1RC1LC_0LD0RG_0LD0LE_1LF1LE_1RG0RB_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A B [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_724_13 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD1RA_0LE0LB_0LB---_1LG0LD_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_724_14 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0LB0LE_1LG1LF_0LG---_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_724_15 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG0LE_1LG0LF_1RE---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=10 *)
Lemma bec7_724_16 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0LF1LE_1LD0LE_0RF1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0RF1RE_1RD0RE_0LF1LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_724_17 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0RF1LE_1LD0LE_1LA0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0LF1RE_1RD0RE_1RA0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_724_18 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD---_1LE0RD_0LE0LF_1RF1RG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD---_1RE0LD_0RE0RF_1LF1LG_1RE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_724_19 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RC_0RE0LD_1LC1RF_---0RB_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LC_0LE0RD_1RC1LF_---0LB_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_724_20 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LE_0LC0RA_1LC0LF_1RD0LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_724_21 : ~halts (TM_from_str "1RB0RB_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_724_22 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RD1RC_1LE0RD_0LE0LF_1RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1LD1LC_1RE0LD_0RE0RF_1LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_724_23 : ~halts (TM_from_str "1RB0RC_0RC1RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_724_24 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RD0LB_1LF1RE_1RD1RG_1LB0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LD0RB_1RF1LE_1LD1LG_1RB0RF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
