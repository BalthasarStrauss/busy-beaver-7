(* BEC7_1245.v — 11 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1245) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1245_00 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RC1RF_1LG---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LC1LF_1RG---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1245_01 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD0RA_1LE1RD_1LF0LE_1LB1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD0LA_1RE1LD_1RF0RE_1RB1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1245_02 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1RC_1LE0RD_0LE0LF_1RA1LF_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LD1LC_1RE0LD_0RE0RF_1LA1RF_1RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1245_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0RE_1LF1RE_1LB1RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0LE_1RF1LE_1RB1LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1245_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LB_0RF1LG_1RA---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RB_0LF1RG_1LA---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1245_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LB_1RA1LF_0LG---_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RB_1LA1RF_0RG---_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1245_06 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_1RE---_0LF0RG_0RD1LE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_1LE---_0RF0LG_0LD1RE_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1245_07 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD1RD_0RE1LD_1RA0LF_0LD---_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD1LD_0LE1RD_1LA0RF_0RD---_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1;1] [1;1] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1245_08 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RC_0RA0LE_---1LF_1RA1LE_1LG0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1245_09 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD0RC_0LB1RA_1LG1LF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1245_10 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RC_0LD0LE_1RA0LF_1RG1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LC_0RD0RE_1LA0RF_1LG1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
