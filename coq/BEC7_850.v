(* BEC7_850.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 850) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_850_00 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RA1LB_0RA0LE_1RF1LE_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_850_01 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LD_1LE0LC_0LF1LC_1RA---_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_850_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RD0LC_0LE0RG_1LB0RF_1LB0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1LD0RC_0RE0LG_1RB0LF_1RB0LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_850_03 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RG_1RF1LE_0LE0LC_---0LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LG_1LF1RE_0RE0RC_---0RG_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_850_04 : ~halts (TM_from_str "1RB0RB_1RC0RB_0LC1LD_0LE1RA_1LG0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_850_05 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RA_1LC0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat E A B [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_850_06 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_0LE0LD_1RF0RB_1RE0RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_0RE0RD_1LF0LB_1LE0LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_850_07 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LG1LE_---1LF_0LD0RE_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_850_08 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_---0LE_0LG0LF_1RC1RB_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_850_09 : ~halts (TM_from_str "1RB0RD_0RC---_1LC1LD_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RC1RD_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_850_10 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1RF_1LE0RE_1RB0LE_---0LG_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1LF_1RE0LE_1LB0RE_---0RG_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_850_11 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD0LB_1LE---_1RF1LE_1RG0RF_0LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_850_12 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LA0RB_---1LE_1RD0LF_0LE1LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RA0LB_---1RE_1LD0RF_0RE1RC_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_850_13 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RE1LD_0LB1LG_1RF1LE_1RB0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_850_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RE0LC_1RA0RF_0RG---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LE0RC_1LA0LF_0LG---_0RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_850_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LF1LD_0RE---_0RC1RE_0LG0RB_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RF1RD_0LE---_0LC1LE_0RG0LB_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_850_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1LF1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1RF1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_850_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0LE0RG_1RF1RG_1RE---_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0RE0LG_1LF1LG_1LE---_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_850_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA0LB_1RF1RG_0LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA0RB_1LF1LG_0RD0LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C D [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_850_19 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RF_1RA1LD_1RF1RE_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LF_1LA1RD_1LF1LE_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_850_20 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD1LC_1RE0LC_0RG0RF_1RA1RD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD1RC_1LE0RC_0LG0LF_1LA1LD_---1RD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F C (@nil Sym) (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_850_21 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD0RG_1RE1RD_1LB---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD0LG_1LE1LD_1RB---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_850_22 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD1LC_1RE0LC_1RE0RF_1RA1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD1RC_1LE0RC_1LE0LF_1LA1LD_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_850_23 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RE0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_850_24 : ~halts (TM_from_str "1RB0RF_0LC0RC_0LE0LD_1LE---_1RF1LG_0RA1LG_0LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A F [1] [0] [0;1] [1;0] 5000%N. Qed.
