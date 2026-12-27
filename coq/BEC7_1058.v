(* BEC7_1058.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1058) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1058_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_---0LD_1LG0LF_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1058_01 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1LA0LD_1LE0LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1058_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1RE1LF_1LA0LG_---0RE_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_03 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD0RG_1LE0RD_0LE1LF_---0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RB_0LD0LG_1RE0LD_0RE1RF_---0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_04 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1LG_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1RG_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_05 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RD_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LD_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_06 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_0LE1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_0RE1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_07 : ~halts (TM_from_str "1RB1RE_0LC0LB_---1LD_1RA1LD_1LF0RF_0RG1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RB_---1RD_1LA1RD_1RF0LF_0LG1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_08 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LC_1RG0RE_0RF1RE_1LB1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RB_1LD1RC_1LG0LE_0LF1LE_1RB1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1058_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE0LD_0LC1LB_1RF1RG_1RB1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE0RD_0RC1RB_1LF1LG_1LB1LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1058_10 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RF_1LA0RD_0RG0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LF_1RA0LD_0LG0RB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1058_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA1LF_0RD0RG_1RG1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA1RF_0LD0LG_1LG1RD_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1058_12 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RE1LD_0RE0LD_0LB1RA_1RG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LE1RD_0LE0RD_0RB1LA_1LG0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_0LD1LA_1LD0RE_0RC0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_0RD1RA_1RD0LE_0LC0LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_0LD1LA_1LD0RE_0RC1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_0RD1RA_1RD0LE_0LC1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1058_15 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_1LE0LD_0RA0RG_1LD---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_1RE0RD_0LA0LG_1RD---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_16 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_1LA1RG_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA1LG_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_17 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RF_0LD0LA_1LD0RE_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RD_1LD1LF_0RD0RA_1RD0LE_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1058_18 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF0LE_0LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1058_19 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF1LG_1LA0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1058_20 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD0RD_1LA1RG_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_0LD0LD_1RA1LG_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1058_21 : ~halts (TM_from_str "1RB1RF_0LC---_1LF0LD_1LE1LE_0LC0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1058_22 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE0RD_1LB1RD_0RF1RG_1LC1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RB_1LE0LD_1RB1LD_0LF1LG_1RC1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1058_23 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA0RD_1LE1RD_1LC0LE_0RB0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA0LD_1RE1LD_1RC0RE_0LB0LB_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1101 *)
Lemma bec7_1058_24 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD0RA_1RE0LE_0RA1RC_1RE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RF_1RD0LA_1LE0RE_0LA1LC_1LE1RG_0RD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;0] [1] 5000%N. Qed.
