(* BEC7_1948.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1948) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1948_00 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_1LE1RA_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_1RE1LA_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1948_01 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0LD0RA_1RG1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0RD0LA_1LG1LA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1948_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RG_1RA1RF_0LD---_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LG_1LA1LF_0RD---_0LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1948_03 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_1LE0RG_1RA---_1RA0RD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_1RE0LG_1LA---_1LA0LD_0LF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1948_04 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD1LB_0RE0LG_1LB1RA_0LE0RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1948_05 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1RC_1LA0LD_1RA0LE_0RG0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1LC_1RA0RD_1LA0RE_0LG0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1948_06 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD1RF_1LE1RD_0RC0LE_1RE0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD1LF_1RE1LD_0LC0RE_1LE0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1948_07 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1RC_0RE0LD_1LF1RA_1LD1RG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RD1LC_0LE0RD_1RF1LA_1RD1LG_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1948_08 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1RC_1LE0RC_0RA0LF_0LE1LD_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LD1LC_1RE0LC_0LA0RF_0RE1RD_0LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1948_09 : ~halts (TM_from_str "1RB0RG_0LC1LC_0LE1LD_1RD1LB_1RF1LE_0RA0RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F A [0] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1948_10 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LD1RC_0RE0LD_0LC1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LC_1RD1LC_0LE0RD_0RC1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1948_11 : ~halts (TM_from_str "1RB0RG_0LC1RG_1LA1LD_1LE---_0LF0LE_1RG1LE_0RA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1948_12 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA1RC_1RE0LF_1LD---_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA1LC_1LE0RF_1RD---_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1948_13 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD---_0RE0RA_1LE1LF_0LB0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_1LD---_0LE0LA_1RE1RF_0RB0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1948_14 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD---_1LE0LB_1RA0RB_0LD0LC_0RA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1948_15 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RB_1LE0LE_1LF0LD_0RB0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0LB_1RE0RE_1RF0RD_0LB0LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1948_16 : ~halts (TM_from_str "1RB0RG_1LC0LA_1LD1RC_1LE0LD_0RE1RF_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_1RD1LC_1RE0RD_0LE1LF_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1948_17 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RC1RD_1RF1LE_1LB1RE_0LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0LC1LD_1LF1RE_1RB1LE_0RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1948_18 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC1RB_1RF---_1RA1RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC1LB_1LF---_1LA1LG_0LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1948_19 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_0LC1LE_1RF1LD_---0RD_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_0RC1RE_1LF1RD_---0LD_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1948_20 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LC0LD_1LE0LD_0RE1RF_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_0RC0RD_1RE0RD_0LE1LF_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1948_21 : ~halts (TM_from_str "1RB0RG_1LC0RB_1LD1RC_0RE0LD_0LC1RF_0RA---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1948_22 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD1RC_0RE0LD_0LC1RF_0RA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_1RD1LC_0LE0RD_0RC1LF_0LA0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1948_23 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1948_24 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_1LE0LD_1RB0LD_1RA1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_1RE0RD_1LB0RD_1LA1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
