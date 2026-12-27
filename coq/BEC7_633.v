(* BEC7_633.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 633) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_633_00 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0LC_1LE1LC_1RF0RA_0RC0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0RC_1RE1RC_1LF0LA_0LC0LA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_633_01 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RD0LC_1LE1RA_0LF1LD_1RG---_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1LD0RC_1RE1LA_0RF1RD_1LG---_0LG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_633_02 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1LF_1LE0RC_1RF---_1LA0LC_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_633_03 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD0RB_1LA1LD_0LF0RE_1RB---_0LD1RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_633_04 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LD_1RF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_633_05 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1RA_0LE---_1RF0LE_0LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_633_06 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RF1LD_0LE0LB_1LF1RB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_633_07 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0LE0LB_0RB1LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_633_08 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0LE0LB_0RB1RB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_633_09 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0LE0LD_0RB1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_633_10 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RC1LD_0LE0LB_1LF1RB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_633_11 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RG1LD_1LE1RF_0LF---_0LC1LF_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_633_12 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RE1RD_0LE---_1RA1LF_1LG1LB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_633_13 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RE1RD_1LC0LE_1RA1LF_1LG1LB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_633_14 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RE1RD_0LE---_1RA1LF_1RF1LB_0LD1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_633_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_1RE0LF_1LG1LF_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_633_16 : ~halts (TM_from_str "1RB0RA_0LC1RD_1RA1LD_1LE1LF_0LB---_0LG1LF_1RC1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_633_17 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1RD_0LE1LD_1RC1LF_1LG1RD_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_633_18 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LD1LC_1RE1LF_---1RA_0LF0LC_0RE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_633_19 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD0LB_1RE0RF_1LF0RA_1RG1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD0RB_1LE0LF_1RF0LA_1LG1RB_0RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B F [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_633_20 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD1RA_0LE---_0LB0LF_1LB1LG_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=10 d1=011 *)
Lemma bec7_633_21 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LF_0LE1LG_1RA0LB_1LC1LC_---1LC") c0.
Proof. solve_bec7_vm 1000%N 2%nat C A B [1;0] [1;0] [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_633_22 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0RE_1LE0LG_1RF1LC_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_633_23 : ~halts (TM_from_str "1RB0RA_1LB1LC_0LD1RF_1RD1LE_1RC1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_633_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF---_1RC1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
