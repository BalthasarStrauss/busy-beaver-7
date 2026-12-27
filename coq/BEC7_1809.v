(* BEC7_1809.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1809) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_1809_00 : ~halts (TM_from_str "1RB0RE_1RC1RF_1RD1LE_1LC0RB_1LC1LF_1RG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LF_1LD1RE_1RC0LB_1RC1RF_1LG0RE_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1809_01 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD1LB_1LA1RD_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD1RB_1RA1LD_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1809_02 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD---_1LE1RD_0RF1LA_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_0LD---_1RE1LD_0LF1RA_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1809_03 : ~halts (TM_from_str "1RB0RF_0LC---_1RC1RD_0RE0RA_1LE1LC_1LG0RF_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LC1LD_0LE0LA_1RE1RC_1RG0LF_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1809_04 : ~halts (TM_from_str "1RB0RF_0LC0LE_0LD1LC_1RE0LC_1RA1LG_1RA0RA_---0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1809_05 : ~halts (TM_from_str "1RB0RF_0LC0RC_0LE0LD_1LE---_1RF1LG_0RA1RG_0LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A F [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1809_06 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB1RD_1LD0RA_---1RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB1LD_1RD0LA_---1LG_0RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1809_07 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LB_1RB0LE_1RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RB_1LB0RE_1LG0LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1809_08 : ~halts (TM_from_str "1RB0RF_0RC1RG_0LD1RC_1RE0RF_1LA0LE_1LE1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_0RD1LC_1LE0LF_1RA0RE_1RE1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1809_09 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD1LB_1RE1RD_1LC0RA_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0LD1RB_1LE1LD_1RC0LA_1LG---_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1809_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LE1LA_1LC---_1RG1RG_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RE1RA_1RC---_1LG1LG_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1809_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RE0LD_1RA0LC_1RD1RF_0RG---_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LE0RD_1LA0RC_1LD1LF_0LG---_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1809_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RD0RA_1RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LD0LA_1LG1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1809_13 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE0LC_1LF1RE_1RA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE0RC_1RF1LE_1LA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1809_14 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0RE_1RE0LD_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0LE_1LE0RD_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1809_15 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RC_1LE0LD_0RF1LC_1RA1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LC_1RE0RD_0LF1RC_1LA1LG_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1809_16 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD1RC_1LE1RG_0RC1LF_1LE0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD1LC_1RE1LG_0LC1RF_1RE0RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F E [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1809_17 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0LA_1LE0LD_1LF1LD_0LG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD0RA_1RE0RD_1RF1RD_0RG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1809_18 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1RC_1LA0LD_1RA1RE_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1LC_1RA0RD_1LA1LE_0LG0RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1809_19 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RC_0LD0LE_1RA1LE_1RC1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LC_0RD0RE_1LA1RE_1LC1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1809_20 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RA_1RE0LD_0RF1RE_1LC1LB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LA_1LE0RD_0LF1LE_1RC1RB_0RE0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1809_21 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RD_1LB1RE_0RF1RD_1LD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1LD_1RB1LE_0LF1LD_1RD0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1809_22 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RE0LD_1LC0LC_1LB1RF_1RA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_0LE0RD_1RC0RC_1RB1LF_1LA0LD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1809_23 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RC0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LC0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1809_24 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD1RC_1LE0LD_0RE1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RD1LC_1RE0RD_0LE1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
