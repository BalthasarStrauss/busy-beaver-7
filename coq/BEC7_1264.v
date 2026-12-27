(* BEC7_1264.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1264) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1264_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1RA1RG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1LA1LG_1LB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1264_01 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_0RF1LE_0LF0LC_1LA0RG_0LB1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1264_02 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_0LE0RC_0LF0RD_0LB1LG_1LF0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1264_03 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RG_1LE0RC_1LG0LF_0LE1LD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0LG_1RE0LC_1RG0RF_0RE1RD_0RB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1264_04 : ~halts (TM_from_str "1RB0LA_0LC0LE_1RE0RD_1LB1RD_1RC0RF_1RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RE_1LE0LD_1RB1LD_1LC0LF_1LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1264_05 : ~halts (TM_from_str "1RB0LA_0LC0RC_1LD1LA_0RE---_1RB1RF_1RE1RG_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1RD1RA_0LE---_1LB1LF_1LE1LG_1RF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1264_06 : ~halts (TM_from_str "1RB0LA_0LC1RC_1RF0RD_0RE---_0LF0RB_1LG0RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LC_1LF0LD_0LE---_0RF0LB_1RG0LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1264_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_1RG0RF_0LG0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_1LG0LF_0RG0RE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1264_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_0LG0RD_---1LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_0RG0LD_---1RE_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1264_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_1LG0RD_0RA0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_1RG0LD_0LA0RE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1264_10 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_1RB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_1LB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1264_11 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_1RB1RF_0LC0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_1LB1LF_0RC0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1264_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_---1RE_1RF0RE_1LG0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_---1LE_1LF0LE_1RG0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1264_13 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LD1RD_0RE0LC_1LC0RF_1LA1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RD1LD_0LE0RC_1RC0LF_1RA1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1264_14 : ~halts (TM_from_str "1RB0LA_1LC1LE_---0LD_1LA1RD_0RG1RF_1LD0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_---0RD_1RA1LD_0LG1LF_1RD0LE_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1264_15 : ~halts (TM_from_str "1RB0LA_1LC1LG_0RE0LD_0LC0RA_0RB1RF_1LA0RD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RG_0LE0RD_0RC0LA_0LB1LF_1RA0LD_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1264_16 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LD1RD_0RE0LC_1LC0RF_1LA1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_1RD1LD_0LE0RC_1RC0LF_1RA1LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1264_17 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RD_1RE1RD_1LF0RE_0LF0LG_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LD_1LE1LD_1RF0LE_0RF0RG_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1264_18 : ~halts (TM_from_str "1RB0LA_1RC0LE_1LD1RF_1RA1LB_0LB---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1264_19 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LD1LA_1RE0LD_0RE0RF_1LG1RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1264_20 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD---_1LB0RE_0RF1LE_1LG1RF_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD---_1RB0LE_0LF1RE_1RG1LF_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1264_21 : ~halts (TM_from_str "1RB0LC_0LB1RC_1LA0RD_1RE0RF_1LG0RD_1LC---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1LC_1RA0LD_1LE0LF_1RG0LD_1RC---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1264_22 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RA_1LB0RG_0LB1LF_0RD---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LA_1RB0LG_0RB1RF_0LD---_1LD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1264_23 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RF_1LE0RA_1RB0LE_0RD1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1LF_1RE0LA_1LB0RE_0LD1LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1264_24 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_1RE0LD_0RE0RB_1LB1LA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
