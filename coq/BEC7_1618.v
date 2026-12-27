(* BEC7_1618.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1618) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1618_00 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_1LF0RA_1RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_1RF0LA_1LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1618_01 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_1RA0RG_0LC---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_1LA0LG_0RC---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1618_02 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LC_1LE0LG_1RF0RA_0RC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0RC_1RE0RG_1LF0LA_0LC0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1618_03 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0RD_1RE0LD_0RB1RG_1RE0RC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0LD_1LE0RD_0LB1LG_1LE0LC_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1618_04 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE---_1RA1LF_0RB0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE---_1LA1RF_0LB0LG_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C F [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1618_05 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1RA1RE_1LF0RE_0LF1LD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD1LC_1LA1LE_1RF0LE_0RF1RD_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1618_06 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RE0RD_1LB1RD_0RF1RA_1LC1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1LE0LD_1RB1LD_0LF1LA_1RC1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1618_07 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RA1RE_1LF0RE_0LF0LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RD1LC_1LA1LE_1RF0LE_0RF0RD_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1618_08 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RD0LB_1LE1RD_0RA0LE_0RD---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LD0RB_1RE1LD_0LA0RE_0LD---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1618_09 : ~halts (TM_from_str "1RB1RG_0LC1RA_---1RD_1LE0RD_0LE1LF_1RA1LC_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LA_---1LD_1RE0LD_0RE1RF_1LA1RC_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1618_10 : ~halts (TM_from_str "1RB1RG_0LC1RD_0LC0LD_1RA1RE_1LC0RF_0RE1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LD_0RC0RD_1LA1LE_1RC0LF_0LE1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1618_11 : ~halts (TM_from_str "1RB1RG_0LC1RD_0LC1LA_0RE---_1LF1RE_1RE1LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LD_0RC1RA_0LE---_1RF1LE_1LE1RA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1618_12 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD0RA_0RE1LB_1RC1RE_0LB0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD0LA_0LE1RB_1LC1LE_0RB0RB_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1618_13 : ~halts (TM_from_str "1RB1RG_0RC0RG_1RD---_1LE0RD_0LE0LF_1LG1RD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_1LD---_1RE0LD_0RE0RF_1RG1LD_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1618_14 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1LB_0RF0LE_0LB1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1RB_0LF0RE_0RB1LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1618_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RA0LD_0LE1LB_1LF0LD_1RA---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LA0RD_0RE1RB_1RF0RD_1LA---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1618_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1LE1RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1RE1LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1618_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LB_0RB1LF_1RA---_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RB_0LB1RF_1LA---_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1618_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LB_1RF1RB_1RA---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RB_1LF1LB_1LA---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1618_19 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LB_1RF1LC_1RA---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RB_1LF1RC_1LA---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1618_20 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_0LE0RG_0RF1LE_1RD1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_0RE0LG_0LF1RE_1LD1RD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1618_21 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA---_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1618_22 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE0LD_0RF0LC_0RA1RA_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_1RE0RD_0LF0RC_0LA1LA_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1618_23 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LC1LB_1RD---_1RB1RA_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0RC1RB_1LD---_1LB1LA_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1618_24 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RF_1LC1RE_0LC0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RC_1RE1LF_1RC1LE_0RC0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1;1] [0;0] [1] [1] 5000%N. Qed.
