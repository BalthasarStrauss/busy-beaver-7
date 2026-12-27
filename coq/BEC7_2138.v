(* BEC7_2138.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2138) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2138_00 : ~halts (TM_from_str "1RB---_1LC0RE_---1LD_1RB0LD_0RG1RF_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_---1RD_1LB0RD_0LG1LF_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2138_01 : ~halts (TM_from_str "1RB---_1LC0RE_0LE1LD_1LC0LB_1RF0LG_0RF1RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_2138_02 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_1LC0LB_0LF---_1RG0LF_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2138_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1RC0RD_0RB0LF_0LE1RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0LD_1LC0LD_0LB0RF_0RE1LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2138_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1RC0RD_0RB0LF_0LE1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0LD_1LC0LD_0LB0RF_0RE1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2138_05 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1RE0RF_0RB1RD_1RE0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1LE0LF_0LB1LD_1LE0RB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2138_06 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LG0LB_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2138_07 : ~halts (TM_from_str "1RB---_1LC1LE_1LD0LB_1RE1LB_0LF0RE_0RD1LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2138_08 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD1RE_0RA1LF_1LC0RF_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0LA1RF_1RC0LF_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2138_09 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RG---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LG---_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2138_10 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_---0RF_1RB0RG_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_---0LF_1LB0LG_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2138_11 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RB_0LD1RF_0RG1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LB_0RD1LF_0LG1LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2138_12 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_0LD0RF_1RB0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_0RD0LF_1LB0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2138_13 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_1LF0RF_1RB0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_1RF0LF_1LB0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2138_14 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0RD_1RE0LD_0RB1RE_---1RG_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2138_15 : ~halts (TM_from_str "1RB---_1LC1RG_0RD0LC_0LB1RE_0RF---_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LD0RC_0RB1LE_0LF---_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2138_16 : ~halts (TM_from_str "1RB---_1RC0LB_0RD1RC_1LE0RF_1LB0LB_1RG0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_0LD1LC_1RE0LF_1RB0RB_1LG0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2138_17 : ~halts (TM_from_str "1RB---_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2138_18 : ~halts (TM_from_str "1RB---_1RC0RD_1RD---_0RE1RD_1LF1RE_0LG0LF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1LD---_0LE1LD_1RF1LE_0RG0RF_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2138_19 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0RE_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2138_20 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2138_21 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RD_1RE1RD_0RF---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LD_1LE1LD_0LF---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2138_22 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_---0LF_1LC0LG_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2138_23 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RC_0RB1LE_0LG1LD_1LG---_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2138_24 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RC_0RB1LE_0LG1LF_1LG---_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.
