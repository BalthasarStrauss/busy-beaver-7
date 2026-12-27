(* BEC7_088.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 88) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=01 *)
Lemma bec7_088_00 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LD0LC_0RE0RF_1LB1RD_0RG1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_1RD0RC_0LE0LF_1RB1LD_0LG1LE_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_088_01 : ~halts (TM_from_str "1RB1RA_1LC1LF_---1LD_1LE0LD_0RB1RG_1LG0RE_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_---1RD_1RE0RD_0LB1LG_1RG0LE_0LF1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_088_02 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_0RB1RF_0RG---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_0LB1LF_0LG---_0RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_088_03 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RB_1RA0LE_0LG1LC_0LA1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LB_1LA0RE_0RG1RC_0RA1RD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_088_04 : ~halts (TM_from_str "1RB1RB_0LB0RC_1LD0RG_1RE0LD_0RF1RE_1LC1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RB0LC_1RD0LG_1LE0RD_0LF1LE_1RC1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_088_05 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD---_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LG_0RD---_1RE0LD_0RE0RF_1LA1LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_088_06 : ~halts (TM_from_str "1RB1RB_1LC---_1RD0LC_0RE1RA_1RE1RF_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC---_1LD0RC_0LE1LA_1LE1LF_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_088_07 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LC_1RA0LE_0LG0LF_1RA0RA_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_088_08 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF0RG_1LD1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF0LG_1RD1LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_088_09 : ~halts (TM_from_str "1RB1RC_1LC---_0RG1RD_1LE0RD_0LE1LF_1RA1RD_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0LG1LD_1RE0LD_0RE1RF_1LA1LD_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_088_10 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA1LE_1RE1LF_1RA0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_088_11 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE0LD_0LC0LF_0RB1RA_1LB---_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LE0RD_0RC0RF_0LB1LA_1RB---_1LB0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_088_12 : ~halts (TM_from_str "1RB1RC_1LC1RB_0LD0LC_0LE0RA_1RF0RG_1RE---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LB_0RD0RC_0RE0LA_1LF0LG_1LE---_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_088_13 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE1LD_1LC0LF_1RA0RE_1RG0LB_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_088_14 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RF0LD_1LE0LC_1LC0RF_---0RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_1LF0RD_1RE0RC_1RC0LF_---0LA_1LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_088_15 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1RE0RF_0LF---_0RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1LE0LF_0RF---_0LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_088_16 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RD1LD_0LE1LD_1RA0LF_---1LG_1RF1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_088_17 : ~halts (TM_from_str "1RB1RD_1LC1RC_---1RA_1RE1RD_1LF0RD_1RB0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LC_---1LA_1LE1LD_1RF0LD_1LB0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_088_18 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0RF_1LE0RD_0LE0LA_1LA1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD0LF_1RE0LD_0RE0RA_1RA1LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_088_19 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1RG0LF_---1LD_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_088_20 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LB0LF_---1LD_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_088_21 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_088_22 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RF_1LE0RD_0LE0LA_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RB_1RA0LF_1RE0LD_0RE0RA_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_088_23 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1RD_0RA0LC_1RF---_1LG0RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD1LD_0LA0RC_1LF---_1RG0LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_088_24 : ~halts (TM_from_str "1RB1RE_0RC1RE_1RD0RB_0LA1RC_1LF---_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LE_1LD0LB_0RA1LC_1RF---_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
