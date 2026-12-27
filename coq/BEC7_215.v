(* BEC7_215.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 215) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_215_00 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB1RE_0LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_215_01 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0RD_---0LC_1LA1LE_0RA0RF_1RC0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_215_02 : ~halts (TM_from_str "1RB1LG_1RC0LF_1RD0RD_1RE0RC_0LF0LA_0LB1LF_---0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_215_03 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD0LC_1RE1LC_0LF0RE_1LA0LB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_215_04 : ~halts (TM_from_str "1RB1LG_1RC1RC_1RD0RD_0RE1RD_1LF0RE_0LF1LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1LD0LD_0LE1LD_1RF0LE_0RF1RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_215_05 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RC_0LD0LE_1RF1LE_1RG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LC_0RD0RE_1LF1RE_1LG0LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_215_06 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD---_1LE1RG_1LF0LE_0RA0RB_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RD_1RD---_1RE1LG_1RF0RE_0LA0LB_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_215_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RF0LG_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1LF0RG_1LG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_215_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RF0RC_1RG---_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1LF0LC_1LG---_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_215_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC0LF_1RF1LC_0RG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC0RF_1LF1RC_0LG---_1RB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_215_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RE1RF_0LC1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LE1LF_0RC1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_215_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB0RF_1RG0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB0LF_1LG0RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_215_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1LE1LD_1RF0RA_1RG0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1RE1RD_1LF0LA_1LG0LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_215_13 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0RF0RA_0LA0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0LF0LA_0RA0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_215_14 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RA1RF_1LG0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LA1LF_1RG0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_215_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---1RA_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---1LA_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_215_16 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_0RE0LD_0LA1LA_0RA1RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_0LE0RD_0RA1RA_0LA1LG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_215_17 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE1LD_1LC0LD_---0RF_0RG0RA_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE1RD_1RC0RD_---0LF_0LG0LA_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_215_18 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RG_1LE0RD_0LE1LF_1LA0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LG_1RE0LD_0RE1RF_1RA0RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_215_19 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_215_20 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1RA_1RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1LA_1LC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_215_21 : ~halts (TM_from_str "1RB1RB_0LC0LG_1LE1LD_1LB---_1RF1LE_0RA0RF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_215_22 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0RA_1RE1RD_1LB0RD_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD0LA_1LE1LD_1RB0LD_0RB1RG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_215_23 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0RA_1RE1RG_1LB0RD_0LB1LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD0LA_1LE1LG_1RB0LD_0RB1RE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_215_24 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0RE_1LE1RD_1LF0LE_0RA1LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LG_1LD0LE_1RE1LD_1RF0RE_0LA1RE_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
