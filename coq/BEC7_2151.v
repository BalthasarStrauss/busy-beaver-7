(* BEC7_2151.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2151) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2151_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_1RF1LG_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_1LF1RG_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2151_01 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LG0LB_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2151_02 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1LB_0RB0LD_0RF1RG_1RC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1RD1RB_0LB0RD_0LF1LG_1LC0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2151_03 : ~halts (TM_from_str "1RB---_0RC---_1LD1RC_0LE0LD_1RF0RC_0RG1RB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_1RD1LC_0RE0RD_1LF0LC_0LG1LB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2151_04 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RE_1LB1RG_0RF---_1RD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LE_1RB1LG_0LF---_1LD0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2151_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_2151_06 : ~halts (TM_from_str "1RB---_0RC0RF_1LC0LD_1LE1LF_1RF1LD_0LG0RB_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2151_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RG_0LD0LE_1RE1RB_1LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LG_0RD0RE_1LE1LB_1RD1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2151_08 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RG_0RE---_1LF0RB_0LB0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LG_0LE---_1RF0LB_0RB0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2151_09 : ~halts (TM_from_str "1RB---_1LC---_0LG0RD_1RE1LD_1RF0RE_0RB0LC_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2151_10 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RF1LE_1LB1RE_0RG---_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LF1RE_1RB1LE_0LG---_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2151_11 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_1LB---_0LG0RF_1RE0RF_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2151_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF0RF_1RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF0LF_1LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2151_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LG1LD_1RB1LG_0RF0RE_0LB0LD_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2151_14 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_---0RF_1RD0RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_---0LF_1LD0LG_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2151_15 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0LE0RF_1RF---_0RG0LB_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0RE0LF_1LF---_0LG0RB_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2151_16 : ~halts (TM_from_str "1RB---_1RC---_1RD0RD_1LE1RD_1RB0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC---_1LD0LD_1RE1LD_1LB0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2151_17 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1LF0LE_---1LC_1LB0RC_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2151_18 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RE_1LB1RD_1LB---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0LD1LE_1RB1LD_1RB---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2151_19 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE1RD_0RC0LE_0LE0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RE1LD_0LC0RE_0RE0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2151_20 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_---0LF_1LB0LG_1RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2151_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LB0RF_---0RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RB0LF_---0LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2151_22 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_0RE---_------") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2151_23 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RD_1LE1RA_1RB0LE_---0RE_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LD_1RE1LA_1LB0RE_---0LE_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2151_24 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0RA---_1RA---_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA---_1LA---_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
