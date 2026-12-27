(* BEC7_1405.v — 8 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1405) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1405_00 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD---_0LD1LA_0RF1RA_1LD1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD---_0RD1RA_0LF1LA_1RD1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1405_01 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1RD_0RE0LC_1LF0RA_1LD1LA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RD1LD_0LE0RC_1RF0LA_1RD1RA_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1405_02 : ~halts (TM_from_str "1RB1RG_1LC0LC_---1LD_0LE0LF_1RA0RE_1LG0LC_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1405_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LC_1RA0LC_1LD0RF_1RE1RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD1RC_1LA0RC_1RD0LF_1LE1LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1405_04 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0LD_0RF0RA_1RF0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0RD_0LF0LA_1LF0LB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1405_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RA0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LA0LB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1405_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1405_07 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RB_1RF0LE_0LD1LC_---1RA_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LB_1LF0RE_0RD1RC_---1LA_0LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
