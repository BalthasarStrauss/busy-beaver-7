(* BEC7_240.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 240) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_240_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_0LE---_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_240_01 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RE_1RA1LC_1RF1RC_1LB0LC_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_240_02 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD---_0LE1LD_1LF0LE_1LG1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_240_03 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_1LF0LE_1LD1LC_1LG1LD_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_240_04 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0RD_1RF0LE_---1LD_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_240_05 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RC_0RE0LD_0LC1RF_0RA---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LC_0LE0RD_0RC1LF_0LA---_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_240_06 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LA0LD_1LE0RF_1LB1RF_0RG0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RA0RD_1RE0LF_1RB1LF_0LG0RC_---1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_240_07 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_0RG0RA_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_0LG0LA_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_240_08 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LF_0RC1LE_0LE0LC_0RA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0RF_0LC1RE_0RE0RC_0LA1RG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_240_09 : ~halts (TM_from_str "1RB0RB_1RC0RA_1RD---_1RE1RE_1LF1RB_0RE1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1LD---_1LE1LE_1RF1LB_0LE1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B G G (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_240_10 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD0LC_0RE1LC_1RF1RE_1LD1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD0RC_0LE1RC_1LF1LE_1RD1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C D [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_240_11 : ~halts (TM_from_str "1RB0RC_1LC1RC_0RA0LD_1LE---_0RF1RE_0LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A C [0;1] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_240_12 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LE1LA_0RB0RD_0RA0LF_0LE0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LD_0RE1RA_0LB0LD_0LA0RF_0RE0RG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_240_13 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_1LB0LE_0RC1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_1RB0RE_0LC1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_240_14 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LC_1RE0LC_0RF0LA_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RC_1LE0RC_0LF0RA_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_240_15 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LG_1LF0RF_1RB0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_240_16 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1RE1LF_0LD---_1LG0RG_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_240_17 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RC_1LB0RG_1LF1RE_0LA0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LC_1RB0LG_1RF1LE_0RA0RF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_240_18 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RC_1LB1RG_1LF1RE_0LA0LF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LC_1RB1LG_1RF1LE_0RA0RF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_240_19 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RF_1LE0RD_1RB0LE_---1RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LF_1RE0LD_1LB0RE_---1LG_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_240_20 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RG_0RD1LE_1LF0RF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LG_0LD1RE_1RF0LF_1LB0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_240_21 : ~halts (TM_from_str "1RB0RE_1LC0LA_0LE1LD_1LC0LG_1RF0LE_0RF1RB_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_240_22 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD1LD_0RE0LC_1LD1RA_1RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD1RD_0LE0RC_1RD1LA_1LD1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_240_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LG_1RF---_0LB0LA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RG_1LF---_0RB0RA_1RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_240_24 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LG_1LF1RF_1RF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RG_1RF1LF_1LF0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
