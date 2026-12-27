(* BEC7_1799.v — 22 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1799) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1799_00 : ~halts (TM_from_str "1RB1RG_0LC0LB_0RD1LB_1RE0RB_0RF1RC_1RG0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LG0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1799_01 : ~halts (TM_from_str "1RB1RG_0LC0RB_0LE1LD_0LC---_1LF1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1799_02 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RA_0RE1LB_0LB1RF_1RC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LA_0LE1RB_0RB1LF_1LC0LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1799_03 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1LB_1RE1RD_1LC0RA_0LB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1RB_1LE1LD_1RC0LA_0RB0RB_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1799_04 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LC0LD_1LE1LF_1RB1LD_---0RA_0LC1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1799_05 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD0LC_1LE0RF_1LC1RE_---1LA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0LD0RC_1RE0LF_1RC1LE_---1RA_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1799_06 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1RB_0RF0LE_1LD1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1LB_0LF0RE_1RD1LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1799_07 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RF1RC_---1LB_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LF1LC_---1RB_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1799_08 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RC_0LD1LE_1LA1RF_0RB0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LC_0RD1RE_1RA1LF_0LB0LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1799_09 : ~halts (TM_from_str "1RB1RG_1LC---_1LD0RD_1RE0LD_0RF1RE_1LC1RA_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD0LD_1LE0RD_0LF1LE_1RC1LA_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1799_10 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RE0LD_1LC1RF_0RG0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LE0RD_1RC1LF_0LG0RE_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1799_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_0LE1LB_1RA0LD_1RE---_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_0RE1RB_1LA0RD_1LE---_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1799_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0RE_1LF1RE_1LB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0LE_1RF1LE_1RB0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1799_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1RE---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1LE---_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1799_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LC_1RA0LC_1LD0RF_1RE1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD1RC_1LA0RC_1RD0LF_1LE1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1799_15 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1RD1RE_1LF1LA_1LA1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1LD1LE_1RF1RA_1RA1RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1799_16 : ~halts (TM_from_str "1RB1RG_1LC1RB_0RD0LC_0LB0RE_1LF1RA_1RF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0LD0RC_0RB0LE_1RF1LA_1LF0LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1799_17 : ~halts (TM_from_str "1RB1RG_1LC1RB_0RD0LC_0LE1RE_0LF0RG_0RB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0LD0RC_0RE1LE_0RF0LG_0LB1RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1799_18 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LC_0LE0RG_0RC1LF_0LE0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LD0RC_0RE0LG_0LC1RF_0RE0LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1799_19 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RA1RD_1LE1RD_0LF0LE_1RC1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_0LA1LD_1RE1LD_0RF0RE_1LC1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1799_20 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1RE_1LB0LD_1RA0RC_1LB0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD1LE_1RB0RD_1LA0LC_1RB0RA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1799_21 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD1RF_1LE1RD_0RC0LE_0LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD1LF_1RE1LD_0LC0RE_0RD0LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.
