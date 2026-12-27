(* BEC7_208.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 208) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_208_00 : ~halts (TM_from_str "1RB0RF_0RC0RB_1RD0LE_1LE0RG_1LA0LF_1LC1LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_208_01 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1RC_1RE1RG_1LA0LE_1LE1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_0RD1LC_1LE1LG_1RA0RE_1RE1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_208_02 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LD_1RB0LE_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RD_1LB0RE_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_208_03 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RD_1LE1RA_1RF0LE_0LB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LD_1RE1LA_1LF0RE_0RB0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_208_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1RC_0RE0LD_1LC1RB_---1RG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1LC_0LE0RD_1RC1LB_---1LG_1LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=001 *)
Lemma bec7_208_05 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD1LC_1LE0RG_1RA0LC_---0RG_0RA1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C G A [0] [0] [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=01 *)
Lemma bec7_208_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RF1RD_1RC1LE_1LD0LE_1RA0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LF1LD_1LC1RE_1RD0RE_1LA0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A E D [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_208_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE1LD_0RA1LB_---0LG_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE1RD_0LA1RB_---0RG_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_208_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_1LD0RA_---1RG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1RD0LA_---1LG_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_208_09 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_---1RE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_---1LE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_208_10 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0RE_1LA---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0LE_1RA---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_208_11 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RA_0LG0LE_1LA0LE_0LG1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LA_0RG0RE_1RA0RE_0RG1RC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_208_12 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RA_1LE0LD_1LA1LC_1RG1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LA_1RE0RD_1RA1RC_1LG1LB_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_208_13 : ~halts (TM_from_str "1RB0RF_1RC1LE_1RD0LA_1RE---_1LC0RA_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RE_1LD0RA_1LE---_1RC0LA_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_208_14 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RG_1LE1RD_1LA0LE_0RA0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LG_1RE1LD_1RA0RE_0LA0RD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_208_15 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD1RG_1LE1RD_1LA0LE_0RA0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1LD1LG_1RE1LD_1RA0RE_0LA0RD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_208_16 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD1RC_1LE0LD_0RE1RF_0RA0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD1LC_1RE0RD_0LE1LF_0LA0LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_208_17 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1RA_1LE1RD_0LF0LE_1RA0RC_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD1LA_1RE1LD_0RF0RE_1LA0LC_1RE1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_208_18 : ~halts (TM_from_str "1RB0RG_0RC0LA_1LD0LC_1RE1LC_1RF0RE_1LB1RA_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_208_19 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_1LE1RG_1LB0LE_---1LD_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD1LA_1RE1LG_1RB0RE_---1RD_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_208_20 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD---_1LE0RD_0LE0LF_1RA1LF_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_1RD---_1RE0LD_0RE0RF_1LA1RF_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_208_21 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD1RD_0RE1RD_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_208_22 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD0LB_1LE1RG_1LF1LE_1RD0LD_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_208_23 : ~halts (TM_from_str "1RB0RG_1LC1LD_0RD0LC_0LB1RE_1RF1RA_0LA0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_0LD0RC_0RB1LE_1LF1LA_0RA0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_208_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE1LF_---0RF_1RB1LD_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1LE1RF_---0LF_1LB1RD_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
