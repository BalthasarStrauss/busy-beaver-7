(* BEC7_213.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 213) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_213_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_213_01 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LC1LD_1RD1RE_0RF1LB_1RG---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RC1RD_1LD1LE_0LF1RB_1LG---_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_213_02 : ~halts (TM_from_str "1RB1LD_1LC1LE_0RB1RA_1LA0LD_0LG1RF_1RE0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_213_03 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1LA_1LC0RE_0RD1RF_1RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_213_04 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1RF1LE_0LD---_1LG1LF_0RB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_213_05 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_1LE0LB_1RC1LE_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_213_06 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_1LF1LC_0RC0RD_1RB---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_213_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RG_0LA1LE_0LD1LF_1RB1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_213_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1RD0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_213_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LB0LF_0RB1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_213_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1RB0LF_1RC1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_213_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_0RA0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_213_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_213_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LE_0LF1RC_---0RB_0LG0LD_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0RE_0RF1LC_---0LB_0RG0RD_0LG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D F [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_213_14 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RD_1LE0RD_0LA0LF_1LG0LF_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_213_15 : ~halts (TM_from_str "1RB1LE_0RC1RA_0LD0RB_1LE---_0LA1LF_0RC0LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_213_16 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LC0LD_1RA1RG_1LD1RF_---1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_0RC0RD_1LA1LG_1RD1LF_---1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_213_17 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LG0LD_0LE1LB_1LA0RC_1RA0RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_213_18 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RF0LD_1LE0LD_1LC0RF_---0RG_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LF0RD_1RE0RD_1RC0LF_---0LG_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_213_19 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RB_1LA0LD_0LF0LA_0LG0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LB_1RA0RD_0RF0RA_0RG0LB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_213_20 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0LF_0LB1LA_1LB---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_213_21 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1LF_0LB1LA_1RB---_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_213_22 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_1RA0LF_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_213_23 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA1RD_0LB0LF_1RG1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_213_24 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD---_1LA0RE_1LA0RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD---_1RA0LE_1RA0LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.
