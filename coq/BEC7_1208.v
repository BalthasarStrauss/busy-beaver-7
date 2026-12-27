(* BEC7_1208.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1208) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1208_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RG0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LG0LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1208_01 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE0RA_0LF1RD_---1LG_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE0LA_0RF1LD_---1RG_1LE1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_1208_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0RA1LD_1LE0LD_0RF1RC_1RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0LA1RD_1RE0RD_0LF1LC_1LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D E [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1208_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0RD_0RA1LE_1LF1RG_1RB0LF_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---0LD_0LA1RE_1RF1LG_1LB0RF_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1208_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RF0LE_1RG0RE_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LF0RE_1LG0LE_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1208_05 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LE1LD_0LB0LG_1RF0LE_0RF0RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1208_06 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD0RA_1LB0LE_1LG0LF_0LD1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LB_1RD0LA_1RB0RE_1RG0RF_0RD1RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1208_07 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LC1LD_1RD1RE_0RF1LB_1RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LB_0RC1RD_1LD1LE_0LF1RB_1LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1208_08 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LC_0RE0LG_0LF---_1RA0RA_0LE1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1208_09 : ~halts (TM_from_str "1RB1RB_1RC1LE_0LD0RA_1LF0LE_1LB0RC_0LG---_1RC0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A B [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1208_10 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_1RE0RE_1LF0RE_0LF0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_1LE0LE_1RF0LE_0RF0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1208_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LD1LE_1RC1RG_0RA1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LF_0RD1RE_1LC1LG_0LA1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1208_12 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD1RE_1LB1RD_0LA0RF_1RE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD1LE_1RB1LD_0RA0LF_1LE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1208_13 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD---_0RE1RD_1LF1RB_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LF_1LD---_0LE1LD_1RF1LB_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1208_14 : ~halts (TM_from_str "1RB1RC_1LA---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1208_15 : ~halts (TM_from_str "1RB1RC_1LA---_1RA0LD_0RF1LE_0LD0LE_1RG0RF_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1LA0RD_0LF1RE_0RD0RE_1LG0LF_0LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1208_16 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RE0LD_0LC1LB_1RB1RA_0LG1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1LE0RD_0RC1RB_1LB1LA_0RG1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1208_17 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RD_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LD_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_1208_18 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RF1LD_0LE1LD_1RA0LF_0LE1LG_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1208_19 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA---_1LE1RD_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_1RA---_1RE1LD_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1208_20 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RF_---0LE_1LF0LB_1RG1LF_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1208_21 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD---_1LE0RD_0LE1LA_0RG1RB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD---_1RE0LD_0RE1RA_0LG1LB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1208_22 : ~halts (TM_from_str "1RB1RD_1LC---_1LA0LD_0LE1LD_1RF1LE_0RG0RF_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1208_23 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1RD_0RF1RE_1LB1RE_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1LD_0LF1LE_1RB1LE_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1208_24 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LC_1RA0RF_1LA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RC_1LA0LF_1RA1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
