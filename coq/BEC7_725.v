(* BEC7_725.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 725) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_725_00 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_0LF1LC_1LB0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_725_01 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1LF_0LE0LD_1RE0RB_0LA1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD1RF_0RE0RD_1LE0LB_0RA1LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0101 *)
Lemma bec7_725_02 : ~halts (TM_from_str "1RB0RD_0RC0RA_0LD1RB_0RE0LC_1RF1RA_1LF0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LA_0RD1LB_0LE0RC_1LF1LA_1RF0RG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_725_03 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_1RF0LE_0RC1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_1LF0RE_0LC1LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_725_04 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RF_1LE0RF_1RB0LE_1RB1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LF_1RE0LF_1LB0RE_1LB1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_725_05 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1LD_1LE0LB_1RF0RE_1LG1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0LA1RD_1RE0RB_1LF0LE_1RG1LE_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_725_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD0LC_0LB1RE_0RF---_1RG0RF_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD0RC_0RB1LE_0LF---_1LG0LF_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_725_07 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD0LC_0RE0RF_0LG1LF_1LA1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD0RC_0LE0LF_0RG1RF_1RA1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_725_08 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RD0LC_0LE---_0RF1LE_1RA1RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1LD0RC_0RE---_0LF1RE_1LA1LG_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_725_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LA1RC_1LE1RD_1LA0LE_0RC0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_0RA1LC_1RE1LD_1RA0RE_0LC0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_725_10 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RF_1LE1RD_1LC0LE_1LA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RB_0RA0LF_1RE1LD_1RC0RE_1RA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_725_11 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0RF_1RG1LE_1RC0LE_1RA0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0LF_1LG1RE_1LC0RE_1LA0LB_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_725_12 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1RG_0RF1LE_1RF0LE_0LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1LG_0LF1RE_1LF0RE_0RG---_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_725_13 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LA0RB_---1LE_0LF0RF_0LE1LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RA0LB_---1RE_0RF0LF_0RE1RC_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_725_14 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE0LD_1RA1LB_1RF1LE_0RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_725_15 : ~halts (TM_from_str "1RB0RE_0LC0RB_0RG1LD_1RA1LF_0LF---_1RG0LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_725_16 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LD1LC_1RB1LF_1RB0RA_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_725_17 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1LC0LF_1RC0RA_0RA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_725_18 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RE0LD_0LC0LG_0RF---_1RA0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LE0RD_0RC0RG_0LF---_1LA0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_725_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RE0LD_1RA0LC_1RF---_1RG1RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LE0RD_1LA0RC_1LF---_1LG1LA_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=1 *)
Lemma bec7_725_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF1RG_1RD0RC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF1LG_1LD0LC_---1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C D [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_725_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LG_0LF1RF_1RD0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RG_0RF1LF_1LD0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_725_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE1RG_1RB0RF_1RD---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE1LG_1LB0LF_1LD---_1RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_725_23 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0LC_0RB1RA_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0RC_0LB1LA_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_725_24 : ~halts (TM_from_str "1RB0RF_0LC1RE_---1LD_1LA0LA_0RE0RA_0LG1RC_1RF0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.
