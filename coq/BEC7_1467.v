(* BEC7_1467.v — 14 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1467) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1467_00 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0RG_0RE0LD_1LF1RC_1LD1RF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0LD0LG_0LE0RD_1RF1LC_1RD1LF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1467_01 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RA_1LE0RE_1RF0LE_0RC1RF_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LA_1RE0LE_1LF0RE_0LC1LF_1LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1467_02 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0RA_1RF0LE_0RC---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LA_1RE0LA_1LF0RE_0LC---_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1467_03 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD0RA_1LE1RD_1LF0LE_1LB1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD0LA_1RE1LD_1RF0RE_1RB1LE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1467_04 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1LC_0LE1LG_1RF0LD_0RF1LG_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1467_05 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD1RC_0RB0LD_0RF---_1RF0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD1LC_0LB0RD_0LF---_1LF0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1467_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1LE1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1RE1LC_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1467_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LB_0RB1RF_1RB1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RB_0LB1LF_1LB1LE_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1467_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0LC1LB_1RE1LB_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE0RD_0RC1RB_1LE1RB_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1467_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RC_0LD0LE_1RA0LF_1LE0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LC_0RD0RE_1LA0RF_1RE0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1467_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RB_1LE0LE_0RC0LF_1RE0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LB_1RE0RE_0LC0RF_1LE0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1467_11 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD1LA_0LE1LC_0LF1LD_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1467_12 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RC_1LE0LB_1RA1LF_1RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD1LC_1RE0RB_1LA1RF_1LD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1467_13 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1RB0LE_0LD1LC_1RC0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1LB0RE_0RD1RC_1LC0RA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
