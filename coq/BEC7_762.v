(* BEC7_762.v — 13 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 762) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=11 *)
Lemma bec7_762_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RG1LD_1LE0LD_0RF0LD_1LE0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LG1RD_1RE0RD_0LF0RD_1RE0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_762_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE0LE_0RF---_1LC0RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE0RE_0LF---_1RC0LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_762_02 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_0RE1LF_1RB1RD_1LC0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_0LE1RF_1LB1LD_1RC0LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_762_03 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LC_0LE0RG_0RF1LD_1RD---_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LD0RC_0RE0LG_0LF1RD_1LD---_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_762_04 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF1RD_1LE0RD_0LE0LC_1RA0RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF1LD_1RE0LD_0RE0RC_1LA0LD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_762_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_0RE0LD_0LC1RF_1LE0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_0LE0RD_0RC1LF_1RE0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_762_06 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RB_0RF0LE_0LD0RB_1LC1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD0LB_0LF0RE_0RD0LB_1RC1LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_762_07 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB1RF_1LE1RD_1LB0LE_0RG---_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1RB1LF_1RE1LD_1RB0RE_0LG---_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_762_08 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LC1LD_0RE1LD_1RA0LF_0LD---_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RC1RD_0LE1RD_1LA0RF_0RD---_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_762_09 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD0RB_0RF0LE_0LD1RC_1LC0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RG_1RD0LB_0LF0RE_0RD1LC_1RC0LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_762_10 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LC0RD_1LE1RD_1RE1LF_---1LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RC0LD_1RE1LD_1LE1RF_---1RA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_762_11 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RC_0LD0LE_1RF1LE_0LE1RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LC_0RD0RE_1LF1RE_0RE1LA_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_762_12 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1LF0LE_0LD1LC_0LA1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1RF0RE_0RD1RC_0RA1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
