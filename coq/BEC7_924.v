(* BEC7_924.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 924) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_924_00 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LA_0LE0LD_1RE0RB_0RG1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0RA_0RE0RD_1LE0LB_0LG1RA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_924_01 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RC_0LD0LE_0RA0LF_1LE1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LC_0RD0RE_0LA0RF_1RE1LE_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D E [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_924_02 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_924_03 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD1RA_1LB0RF_0LB0RF_1RD0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD1LA_1RB0LF_0RB0LF_1LD0LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_924_04 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD1RA_1LB0RG_0LB0RF_1RD---_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD1LA_1RB0LG_0RB0LF_1LD---_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_924_05 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RD1RC_1LE1RA_1LF0RB_1RG0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_0LD1LC_1RE1LA_1RF0LB_1LG0RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_924_06 : ~halts (TM_from_str "1RB1RB_1RC0LB_0LD0RC_0RF1LE_1LF1LA_1RG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_924_07 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD1RB_0LE0LD_1LA0LF_0RF1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD1LB_0RE0RD_1RA0RF_0LF1RG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D E [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_924_08 : ~halts (TM_from_str "1RB1RB_1RC1RF_0LD1RD_0RF1LE_0LD0LE_1RG0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LF_0RD1LD_0LF1RE_0RD0RE_1LG0LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_924_09 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD---_0LE0RE_1LF0RA_0LG1LE_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_924_10 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD---_0LE1LD_1RA0LD_1LE0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD---_0RE1RD_1LA0RD_1RE0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_924_11 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_1RE1RA_1RF1RE_1LC0RE_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_1LE1LA_1LF1LE_1RC0LE_0RC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_924_12 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF---_1LD1RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF---_1RD1LG_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_924_13 : ~halts (TM_from_str "1RB1RC_1LC---_0LD1RA_1LD0LE_1RF1LE_0RG0RF_1LB1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_924_14 : ~halts (TM_from_str "1RB1RC_1LC---_1LE0LD_1LC0RF_0LF1LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_924_15 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA0LE_1LG0LF_1RA0RA_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_924_16 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RF_0RE0RG_1LB1RE_1LB0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LF_0LE0LG_1RB1LE_1RB0LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_924_17 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LD_1RE0LB_1RF0RE_1LG0LA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LA1RD_1LE0RB_1LF0LE_1RG0RA_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_924_18 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1LC1RE_1RF0RE_1RA1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1RC1LE_1LF0LE_1LA1LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_924_19 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_0RE1RB_1LF0RG_0RA0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_0LE1LB_1RF0LG_0LA0RD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_924_20 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RG_1LE0RC_0LF1LG_0LE1LE_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0LG_1RE0LC_0RF1RG_0RE1RE_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_924_21 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD1RF_0RG1LE_1RC0LE_1LG---_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD1LF_0LG1RE_1LC0RE_1RG---_1LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_924_22 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1LG_---1RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1RG_---1LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_924_23 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RG_1RC---_1LF0RE_0LF0LA_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LG_1LC---_1RF0LE_0RF0RA_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_924_24 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RF1RD_---1LA_1LB1RE_0RG1RC_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_0LF1LD_---1RA_1RB1LE_0LG1LC_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
