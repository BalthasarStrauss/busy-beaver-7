(* BEC7_760.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 760) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_760_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE0LD_0LC1LB_0RF0RG_1RB1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE0RD_0RC1RB_0LF0LG_1LB1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_760_01 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LC1LD_1RA0RF_0RG1LD_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0RC1RD_1LA0LF_0LG1RD_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_760_02 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0LE0RG_0RF1RG_1RA0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0RE0LG_0LF1LG_1LA0LE_---0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_760_03 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA0RE_0RF0LB_1RA1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA0LE_0LF0RB_1LA1LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_760_04 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1LE0RC_0RA0RF_0RA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1RE0LC_0LA0LF_0LA1LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_760_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_0LD1LA_1LD0RE_0RC0RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_0RD1RA_1RD0LE_0LC0LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_760_06 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_0LD1LA_1LD0RE_0RC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_0RD1RA_1RD0LE_0LC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_760_07 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LC1LD_1RA0RF_0RA1LD_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_0RC1RD_1LA0LF_0LA1RD_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_760_08 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1RE_0LA1RA_1LF0RG_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD1LE_0RA1LA_1RF0LG_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_760_09 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LC0LD_1LD1RA_0RF---_1LG0LF_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_760_10 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD0LG_1LE0LD_0RF1LD_---1RG_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LB_1RD0RG_1RE0RD_0LF1RD_---1LG_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_760_11 : ~halts (TM_from_str "1RB1RE_1RC1RF_0RD1RG_0LD1LA_1LD0RE_0RG---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0LD1LG_0RD1RA_1RD0LE_0LG---_1RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_760_12 : ~halts (TM_from_str "1RB1RF_0LC0LB_0RE1LD_1LB0LE_0RA---_0RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RB_0LE1RD_1RB0RE_0LA---_0LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_760_13 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA0RD_1LE1RD_1LC0LE_0RB0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA0LD_1RE1LD_1RC0RE_0LB0RA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_760_14 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LA0LB_1LC0RE_1RD1RE_1RG1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RD_1RA0RB_1RC0LE_1LD1LE_1LG1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_760_15 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA0RD_1LE1RD_1LC0LE_0RB1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1LA0LD_1RE1LD_1RC0RE_0LB1LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_760_16 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RC_1RE0LD_0LG0RF_1LC0RA_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LC_1LE0RD_0RG0LF_1RC0LA_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_760_17 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1LE---_1LE1LC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1RE---_1RE1RC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_760_18 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RC_0LE0LD_1RA1LE_0LE0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD1LC_0RE0RD_1LA1RE_0RE0LB_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_760_19 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE0LC_1RB0LE_1LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE0RC_1LB0RE_1RD0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_760_20 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE1RA_1RB0LE_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE1LA_1LB0RE_0RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_760_21 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RC_0LE0LD_1RA1LE_1RG0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LC_0RE0RD_1LA1RE_1LG0LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_760_22 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE---_1LE1RA_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE---_1RE1LA_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_760_23 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0LA_1RC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0RA_1LC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_760_24 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RC_0LE0LD_1RA1LE_0LE0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LC_0RE0RD_1LA1RE_0RE0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
