(* BEC7_1712.v — 18 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1712) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=011 *)
Lemma bec7_1712_00 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD1RA_---1LE_0LF0LE_0RA0RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD1LA_---1RE_0RF0RE_0LA0LG_0RC0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A E F [0] [0] [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1712_01 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RC_0LD0LE_1RA1LE_0LE0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LC_0RD0RE_1LA1RE_0RE0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1712_02 : ~halts (TM_from_str "1RB1RG_0LC0LB_1LE1LD_1LB1LB_1RF1LE_0RA0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1712_03 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD0RB_1LE1RD_1RF0LE_0LF0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1RD0LB_1RE1LD_1LF0RE_0RF0LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1712_04 : ~halts (TM_from_str "1RB1RG_0LC1RD_0LC1LA_0RE---_1LE1RF_0LA1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LD_0RC1RA_0LE---_1RE1LF_0RA1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1712_05 : ~halts (TM_from_str "1RB1RG_0LC1RE_0RD1RC_1LE0RA_1LF1LC_0RB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_0LD1LC_1RE0LA_1RF1RC_0LB0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1712_06 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0RG_1LE1RC_1LF1RE_0RD0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0LD0LG_1RE1LC_1RF1LE_0LD0RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1712_07 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD0RC_0LD0LE_1LF1RF_0RA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RE_1RD0LC_0RD0RE_1RF1LF_0LA0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1712_08 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD1RA_1LE1RD_1LB0LE_0RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1LD1LA_1RE1LD_1RB0RE_0LD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1712_09 : ~halts (TM_from_str "1RB1RG_1LB1LC_1LD1LF_1LE0LD_0RF1LD_---1RA_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_1RD1RF_1RE0RD_0LF1RD_---1LA_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1712_10 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RF0RD_1LE1RD_0LB0LE_0RD0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LF0LD_1RE1LD_0RB0RE_0LD0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1712_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_0LF---_1RA1RF_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_0RF---_1LA1LF_1LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C D [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1712_12 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_1RE1LD_0RC1RF_1LA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_1LE1RD_0LC1LF_1RA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1712_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LC1LB_0RF---_1RB1RA_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0RC1RB_0LF---_1LB1LA_1LF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1712_14 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB0RE_1LF---_1RA0RF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RB0LE_1RF---_1LA0LF_0RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1712_15 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_0RE0RF_1RA1RD_0RE0LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_0LE0LF_1LA1LD_0LE0RB_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1712_16 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RB_1LF0LE_1RF0LD_0RA1LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LB_1RF0RE_1LF0RD_0LA1RD_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1712_17 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_1LE0LD_1RF0LE_0RG0LA_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_1RE0RD_1LF0RE_0LG0RA_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
