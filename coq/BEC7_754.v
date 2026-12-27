(* BEC7_754.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 754) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_754_00 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_0RE1RC_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_0LE1LC_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_754_01 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RE0LD_1RF---_1RG1RC_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LE0RD_1LF---_1LG1LC_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_754_02 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE1RD_1RC1LF_1LE0LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_754_03 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RB_1LA0LE_0LD0LB_0RA1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LB_1RA0RE_0RD0RB_0LA1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_754_04 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA1RB_0LA0RE_---1RF_1LG0RF_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA1LB_0RA0LE_---1LF_1RG0LF_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_754_05 : ~halts (TM_from_str "1RB1LC_0LB1LA_0RD1RG_1RF1RE_---0RC_0LC0RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_0LD1LG_1LF1LE_---0LC_0RC0LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_754_06 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD1RG_1RF1RE_---0RC_0LC0RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD1LG_1LF1LE_---0LC_0RC0LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_754_07 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1RC_1LE0RC_1RG0LF_0LE1LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1LD1LC_1RE0LC_1LG0RF_0RE1RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_754_08 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RG_1LE0LF_0LF1RA_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_754_09 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LF_1LG1RE_1RF0RE_0LB1RA_---0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_754_10 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD1LG_0RB1LD_1RF0LE_0RF1RB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_754_11 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LD_---1LE_0LF1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_754_12 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_0RE0LC_1RE0RF_1RG0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_0LE0RC_1LE0LF_1LG0LE_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_754_13 : ~halts (TM_from_str "1RB1LC_1LC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_754_14 : ~halts (TM_from_str "1RB1LC_1RC---_0RD1LA_1LE1RD_1RC0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_0LD1RA_1RE1LD_1LC0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_754_15 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD1LA_1RF0LE_0LC1LB_---1RG_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_754_16 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RA_1LE1RD_0RF0LE_0LD1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LA_1RE1LD_0LF0RE_0RD1RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_754_17 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0LA_1RE1LF_1LC---_1RG0LF_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_754_18 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1LA0LE_1RA0LF_1RD1LG_1LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_754_19 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RE1RD_1LA0RC_1LF---_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_1LE1LD_1RA0LC_1RF---_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_754_20 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LE0LD_0LC0RG_1LA1LE_0RB0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_754_21 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_1LF0RE_0RG---_0LD0LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_754_22 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD---_1LA0RE_1RF1RD_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD---_1RA0LE_1LF1LD_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_754_23 : ~halts (TM_from_str "1RB1LD_1LC1LD_1LE1LA_1LB0LD_1RF0RE_0RG1RE_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_754_24 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LD0LC_0RE0LE_---0LF_1RF0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_1RD0RC_0LE0RE_---0RF_1LF0LG_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
