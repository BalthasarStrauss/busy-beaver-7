(* BEC7_1128.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1128) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1128_00 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD0RB_0RG0LE_0LD0LF_1RG---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LB_1RD0LB_0LG0RE_0RD0RF_1LG---_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1128_01 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA0RB_1LE---_0RG0LF_0LE1LD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LC_0RA0LB_1RE---_0LG0RF_0RE1RD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1128_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RF_1LE1RD_0RC0LE_0LA0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD1LF_1RE1LD_0LC0RE_0RA0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1128_03 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF0RG_1LC1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF0LG_1RC1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1128_04 : ~halts (TM_from_str "1RB1RE_0LC1RE_1LD1LC_1RA1LF_1RB0RE_0LG0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1128_05 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RC_1LE0LG_1RA0RF_1LB1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1RD1LC_1RE0RG_1LA0LF_1RB1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1128_06 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LA0RD_1RC---_1LF1RE_0LG0LF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RC_1RA0LD_1LC---_1RF1LE_0RG0RF_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1128_07 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_0RE1LE_1RA0LF_1LG1RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_0LE1RE_1LA0RF_1RG1LD_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1128_08 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA0RB_0RF1LD_1RG---_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA0LB_0LF1RD_1LG---_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1128_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_0LD0RF_1LE---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_0RD0LF_1RE---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1128_10 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RA1LD_0LE---_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1128_11 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD---_1RF0RA_0RD0RE_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD---_1LF0LA_0LD0LE_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1128_12 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LD0RG_0RE1RB_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_1RD0LG_0LE1LB_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1128_13 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0RA1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0LA1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1128_14 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1RD_1LE0RD_0LE1LC_1LA0RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LA1LD_1RE0LD_0RE1RC_1RA0LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1128_15 : ~halts (TM_from_str "1RB1RF_0LC0RG_---1LD_1LE1LG_1RA0LC_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1128_16 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_0RA0RF_1RC0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_0LA0LF_1LC0LG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1128_17 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LC1LA_0RE0RG_0LA1RE_1LC0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_0RC1RA_0LE0LG_0RA1LE_1RC0LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1128_18 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RE1LD_1LB0RA_1RG1RC_---0LE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0LE1RD_1RB0LA_1LG1LC_---0RE_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1128_19 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD1LB_1RE0RD_0LB1RF_1RA1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1128_20 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_0LB1RE_1RF0RG_0LE0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_0RB1LE_1LF0LG_0RE0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1128_21 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD1LC_1RE0LD_0RB1RE_1LE0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD1RC_1LE0RD_0LB1LE_1RE0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1128_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_0LC0RA_---0LG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_0RC0LA_---0RG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1128_23 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RE_1LC1LA_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD0LE_1RC1RA_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1128_24 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0RE_0LC---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD0LE_0RC---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
