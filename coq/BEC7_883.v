(* BEC7_883.v — 13 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 883) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_883_00 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1LC_0LE1LE_1RF0LF_1RA0LF_0LE0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat C G G (@nil Sym) (@nil Sym) [1;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_883_01 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RE1LD_1LC0LD_1LG0RB_1RA---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_0LE1RD_1RC0RD_1RG0LB_1LA---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_883_02 : ~halts (TM_from_str "1RB1RG_0LC1RA_---0RD_1LE1RD_1LF0LE_1RA1LC_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LA_---0LD_1RE1LD_1RF0RE_1LA1RC_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_883_03 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RF_1LE1RD_0RC0LE_---0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LF_1RE1LD_0LC0RE_---0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_883_04 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_883_05 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RA1LA_0LB0LE_0RF---_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_0LA1RA_0RB0RE_0LF---_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F B C [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_883_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LB_1RB1RF_1LF1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RB_1LB1LF_1RF1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_883_07 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB1RE_1RF0LF_0LA0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RB1LE_1LF0RF_0RA0LB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_883_08 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RB_1LE0LE_1RF0LD_0RA1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LB_1RE0RE_1LF0RD_0LA1RB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=10 *)
Lemma bec7_883_09 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0RB_0LE---_0RF1LE_1RA0LD_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD0LB_0RE---_0LF1RE_1LA0RD_0LF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_883_10 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RD_1LE0LD_1LF1LD_0RA---_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_883_11 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_0LE1LC_1RF0LD_0RF0RB_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_883_12 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_1RE1LC_0LF0RE_1RA0LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
