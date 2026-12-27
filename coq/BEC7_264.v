(* BEC7_264.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 264) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_264_00 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RG_1RE0RF_0LE1LA_1LE0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LG_1LE0LF_0RE1RA_1RE0LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_264_01 : ~halts (TM_from_str "1RB1RD_0RC1RF_0RD0RF_1LE1RD_0LA0LE_1LA0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_0LD0LF_1RE1LD_0RA0RE_1RA0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_264_02 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_0RE1RC_1LF0RB_0RG0LF_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_0LE1LC_1RF0LB_0LG0RF_0RC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_264_03 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1LC1RE_1RF0RE_1RA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1RC1LE_1LF0LE_1LA1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_264_04 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RE0RE_---1LF_1LB1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LE0LE_---1RF_1RB1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_264_05 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LF1LA_1RE0RG_0RB1RE_1RE0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_1RF1RA_1LE0LG_0LB1LE_1LE0RF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_264_06 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LG_1LE0RA_1LF1RE_0RG0LF_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0RG_1RE0LA_1RF1LE_0LG0RF_1RE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_264_07 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RD_1LE0RA_1LF1RE_0LG0LF_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0LD_1RE0LA_1RF1LE_0RG0RF_0LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_264_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LG0LF_---1LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_264_09 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1RB0LF_0LG0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_264_10 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB1RE_---0LF_0LD1LG_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_264_11 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD---_1LE0RD_0LE1LA_0RG1LF_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0RD---_1RE0LD_0RE1RA_0LG1RF_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_264_12 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RG_0RA1LE_1LF1RE_0LD0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LG_0LA1RE_1RF1LE_0RD0RF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_264_13 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD1RA_1LA0LD_0RG1LF_1LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD1LA_1RA0RD_0LG1RF_1RD1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_264_14 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_1RA1LD_0RA1RF_---0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_1LA1RD_0LA1LF_---0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_264_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RG---_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LG---_1RB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_264_16 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA1LE_0RF---_1RA0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA1RE_0LF---_1LA0LG_1LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_264_17 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LG1LA_---0RE_1LF0RA_1LG1RF_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_1RG1RA_---0LE_1RF0LA_1RG1LF_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_264_18 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LC1LD_1RA1RE_0RA1LF_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_0RC1RD_1LA1LE_0LA1RF_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_264_19 : ~halts (TM_from_str "1RB1RE_1RC1LG_0RD0RG_1LE---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RG_0LD0LG_1RE---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_264_20 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1RD_1LE0RD_0LE1LC_0RG0RB_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LA1LD_1RE0LD_0RE1RC_0LG0LB_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_264_21 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LE1RD_1RC---_1LF0LF_0RG0LE_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_1RE1LD_1LC---_1RF0RF_0LG0RE_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_264_22 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RA0RD_1LE1RD_0LC0LE_1LC1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_1LA0LD_1RE1LD_0RC0RE_1RC1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_264_23 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RD_1LE0RF_0RC0LE_1RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LD_1RE0LF_0LC0RE_1LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_264_24 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_0RE---_1LE1RA_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_0LE---_1RE1LA_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
