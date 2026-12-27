(* BEC7_1792.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1792) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1792_00 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LB0LE_0LF1RD_1RA---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1792_01 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RG1RF_1LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LG1LF_1RB0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1792_02 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE1LD_1RC1LB_1LA0RG_1RA0RB_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1792_03 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RD_0RA0RF_1LB1RE_1RE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD1LD_0LA0LF_1RB1LE_1LE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1792_04 : ~halts (TM_from_str "1RB1LE_0RC1LC_1RD1LF_0LA0RG_1RB---_1LC0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1792_05 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD1RC_0LB0LD_1RF1RG_1LB0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD1LC_0RB0RD_1LF1LG_1RB0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1792_06 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1LF_0LA1LB_1LF---_1LC0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1792_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_0LC1LB_0RF1RE_0RG0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_0RC1RB_0LF1LE_0LG0LD_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1792_08 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_1RA1RF_1LD1RE_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_---0RD_1LA1LF_1RD1LE_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1792_09 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RD0LC_1LA1RG_0RE1RF_---0RG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1LD0RC_1RA1LG_0LE1LF_---0LG_0LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1792_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LD1LB_0RD1RE_1LF0RA_---0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1792_11 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RA_1LF1RE_1RD0RE_0LG0LF_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LA_1RF1LE_1LD0LE_0RG0RF_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F G [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1792_12 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RB_0LD1RE_0LA0RF_0RG1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LB_0RD1LE_0RA0LF_0LG1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1792_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RC_1LA1RB_0LG0LB_1RC1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1792_14 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB1RG_0LF1RF_0LA1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1792_15 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LA_1RA1RF_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1792_16 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LD_1RF0LG_1LA0LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1792_17 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_0LE1LF_1LF1RF_0LA0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1792_18 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_0LF0LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1792_19 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LG_0LD0LF_---0RE_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1792_20 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA1RG_0LF1RB_1LD0LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1792_21 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RC_0LA1LE_1RF1LD_0LG1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1792_22 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RF_0LD1LA_---0LA_1RB1RG_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0LF_0RD1RA_---0RA_1LB1LG_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1792_23 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RB_0LA0LE_0LD0RF_0RB---_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0LB_0RA0RE_0RD0LF_0LB---_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E A [0;0] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1792_24 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE1LD_1RA0LA_1LE1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
