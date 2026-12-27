(* BEC7_221.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 221) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_221_00 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0RA_1LE1RD_1LB0LE_1RG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1LD0LA_1RE1LD_1RB0RE_1LG0RC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_221_01 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0LG_1LA1LE_---0RF_0RC0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_221_02 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LD0LC_0LE0RG_1LF---_1LA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_221_03 : ~halts (TM_from_str "1RB0LC_0LC1RG_---1LD_1LE0LA_1LF1LD_0RB1RA_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_221_04 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD1RF_0RE0LD_0LC1RA_1RC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD1LF_0LE0RD_0RC1LA_1LC0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=101 *)
Lemma bec7_221_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_1LA1LC_0RB1RE_1LE0LG_---0LD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C E (@nil Sym) (@nil Sym) [1;0;0] [1;0;1] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_221_06 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_1RA0RE_1RF1LG_1LF1RE_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_1LA0LE_1LF1RG_1RF1LE_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_221_07 : ~halts (TM_from_str "1RB0LD_1LC---_1LA1RC_0LE1LD_1RF0LE_0RF1RG_1LG1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_221_08 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF1LD_0LE1LC_1RA0LF_0LA0RG_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_221_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1LD_1LA1LD_0RB1RE_1LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_221_10 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD---_0LA1LE_1LA0RF_1RE1RF_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD---_0RA1RE_1RA0LF_1LE1LF_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_221_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1LE1LB_1LA1LE_0RB1RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_221_12 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LA1LB_0LG0RE_1RG1RF_1LA0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_221_13 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LC_1LE0RB_1LF0RG_1LB1LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RC_1RE0LB_1RF0LG_1RB1RD_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_221_14 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RG_1LE1RC_0LA0RF_1LD1RD_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LG_1RE1LC_0RA0LF_1RD1LD_0RD1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_221_15 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD---_1RE0LD_0RE0RF_1LA1LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_221_16 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RE_1LE1RF_0LA1LB_0RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LE_1RE1LF_0RA1RB_0LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_221_17 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_1RB1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_221_18 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_1RB1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_221_19 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_0LF0LG_0RB1LC_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_221_20 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_221_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RF0RA_1LF1LA_1LG0LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_221_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD1LF_0LB1LA_1RA---_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_221_23 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF0LC_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_221_24 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0LE_0RF1LC_1RD0LC_1RG0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0RE_0LF1RC_1LD0RC_1LG0LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
