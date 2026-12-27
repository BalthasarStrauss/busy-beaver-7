(* BEC7_233.v — 14 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 233) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_233_00 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD1LC_0LE0RD_0RC0LA_1LF1LB_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_233_01 : ~halts (TM_from_str "1RB1RF_1RC1LA_1RD0RD_1LE1RD_---0RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RA_1LD0LD_1RE1LD_---0LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_233_02 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0LF_0RG1LE_1RC0LE_0RD1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0RF_0LG1RE_1LC0RE_0LD1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_233_03 : ~halts (TM_from_str "1RB1RG_0LC0LD_0LD1LB_1LE1LC_1RF1LE_0RA0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=10 *)
Lemma bec7_233_04 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RD1LD_0LE0RF_1LC0LD_1LG---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LC_0LD1RD_0RE0LF_1RC0RD_1RG---_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_233_05 : ~halts (TM_from_str "1RB1RG_0LC1LB_1LE1LD_0LB---_1LF0LG_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=10 *)
Lemma bec7_233_06 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RE1LD_0LB0LD_0RF---_1RG1RD_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LC_0LE1RD_0RB0RD_0LF---_1LG1LD_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_233_07 : ~halts (TM_from_str "1RB1RG_0LC1RD_0LC0LD_1RA1RE_1LC0RF_0RE1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LD_0RC0RD_1LA1LE_1RC0LF_0LE1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_233_08 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RC_0LD0LE_1RF1LE_1RG0RA_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LC_0RD0RE_1LF1RE_1LG0LA_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_233_09 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RC_0LD0LE_1RF1RC_0RG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LC_0RD0RE_1LF1LC_0LG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_233_10 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RE0LD_1LC1RF_0LC0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LE0RD_1RC1LF_0RC0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_233_11 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0RD_1RC1RD_0LA0LF_0LE1LC_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RE0LD_1LC1LD_0RA0RF_0RE1RC_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_233_12 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LC1LA_0RF0RE_1RC---_1LC1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LD_0RC1RA_0LF0LE_1LC---_1RC1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_233_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LC_1RA0RE_1LC1RE_1LD1RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD0RC_1LA0LE_1RC1LE_1RD1LF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
