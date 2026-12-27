(* BEC7_741.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 741) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_741_00 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_1LB1RE_1LF1RF_0RG0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_1RB1LE_1RF1LF_0LG0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_741_01 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LD0LC_1LA1LE_---0LF_1RG0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_1RD0RC_1RA1RE_---0RF_1LG0LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_741_02 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1LE1RD_---1LC_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_741_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RF_1RF0LE_1LA1LD_1RA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LF_1LF0RE_1RA1RD_1LA0LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_741_04 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_0LA1LC_1RF1RE_---1RB_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LG_0RA1RC_1LF1LE_---1LB_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_741_05 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LD0RG_0LE1LD_1LA---_1LB1LF_0RB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_741_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LE_0LA1LC_0RG1RF_0LB---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RE_0RA1RC_0LG1LF_0RB---_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0111 *)
Lemma bec7_741_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_0RF0LC_0RD---_1RG0RB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1LG_0LF0RC_0LD---_1LG0LB_1RD1LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B C (@nil Sym) (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;1;1] [0;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_741_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_0LA1LE_1LA1LG_1RE0RC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_0RA1RE_1RA1RG_1LE0LC_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_741_09 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD0RE_0LA1LD_0RF0RB_1RG---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_0RD0LE_0RA1RD_0LF0LB_1LG---_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_741_10 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_741_11 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_---0LF_1RC0LG_1RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_741_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LA1RF_1RB0LA_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RA1LF_1LB0RA_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_741_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1LG_0RE0RD_0LF0RB_1LC---_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_741_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD---_1LA0LC_0RF0RE_1LC1RE_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD---_1RA0RC_0LF0LE_1RC1LE_0LG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_741_15 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1LC_1RA0RA_0LF1RA_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_741_16 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0LC_0LE1RG_1LF1LC_1RA0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0RC_0RE1LG_1RF1RC_1LA0LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_741_17 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA0RG_0RD0RF_1RE---_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA0LG_0LD0LF_1LE---_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_741_18 : ~halts (TM_from_str "1RB0LE_1LC1RD_---0RD_1LA0RD_0LG1LF_1RG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_741_19 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD1RC_0RB0LD_---0RF_1RG1RA_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD1LC_0LB0RD_---0LF_1LG1LA_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_741_20 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1RC1RD_0LA1LC_1LA1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_1LC1LD_0RA1RC_1RA1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_741_21 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RG_1LE---_1LA1LF_1LA1LD_0RC1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_741_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_1RF0LG_0LE---_1LA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_741_23 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE0RD_1LF1LA_0LA0LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_741_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1RE1LG_1LF1LA_0RD1LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
