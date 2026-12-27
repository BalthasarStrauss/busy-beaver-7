(* BEC7_2157.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2157) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2157_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LC_1RE1RG_1RF0RB_1LB0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RC_1LE1LG_1LF0LB_1RB0LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_01 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RG_0RE1RF_1LC1RE_1LE---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1LG_0LE1LF_1RC1LE_1RE---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2157_02 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RC_1LE0LG_1RF1LG_1RB0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_03 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0RG_1RE1RC_1LF---_1LB0RF_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0LG_1LE1LC_1RF---_1RB0LF_1LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2157_04 : ~halts (TM_from_str "1RB---_0LB1LC_1RD1RG_1RG1RE_0RF---_0LC1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD1LG_1LG1LE_0LF---_0RC1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2157_05 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_1RF1RG_---0RG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_1LF1LG_---0LG_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2157_06 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_1RF1RG_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_1LF1LG_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_07 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LB_1RE1LD_0LC0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_08 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_1LB0LF_1RB1LE_1RE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2157_09 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1LC_1RB1LF_1RB0RE_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2157_10 : ~halts (TM_from_str "1RB---_0RC---_1LD0RB_0LD0LE_1RF1RB_1RF0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_1RD0LB_0RD0RE_1LF1LB_1LF0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_2157_11 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RB_1RE1RB_1LF1RE_0LG0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD0LB_1LE1LB_1RF1LE_0RG0RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F G [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2157_12 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_1LE1LF_---0LF_1RC1LD_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RB_1LE1RD_0RC0LE_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LB_1RE1LD_0LC0RE_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_14 : ~halts (TM_from_str "1RB---_0RC1LB_1RD1RG_0RE---_1LF0RB_0LB0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1LD1LG_0LE---_1RF0LB_0RB0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_15 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LC_0LB0RD_0LF---_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2157_16 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LG_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_17 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RC_0RE0LD_0LC1RF_0RG---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LC_0LE0RD_0RC1LF_0LG---_1RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_18 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RF_1LE1RD_0RC0LE_---0RG_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LF_1RE1LD_0LC0RE_---0LG_1LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_19 : ~halts (TM_from_str "1RB---_1LC0LB_0RD0LB_1RF1RE_0RF---_1RG0RD_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LD0RB_1LF1LE_0LF---_1LG0LD_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2157_20 : ~halts (TM_from_str "1RB---_1LC0LB_0RF0RD_0RF0LE_1LB1RG_1RE1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LF0LD_0LF0RE_1RB1LG_1LE1LC_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2157_21 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RG0LE_1RF0RG_1LB1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LE0LD_0LG0RE_1LF0LG_1RB1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2157_22 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_1RE0LB_0LC0RE_1RE1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2157_23 : ~halts (TM_from_str "1RB---_1LC0RE_---1LD_1RB0LD_0RG1RF_1LG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_---1RD_1LB0RD_0LG1LF_1RG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2157_24 : ~halts (TM_from_str "1RB---_1LC0RF_0LC0LD_1RE1RB_1RD1RG_0RB1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RC0RD_1LE1LB_1LD1LG_0LB1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
