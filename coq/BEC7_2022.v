(* BEC7_2022.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2022) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2022_00 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE1RD_0RC1RD_0LF---_0RA0LG_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE1LD_0LC1LD_0RF---_0LA0RG_0RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2022_01 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1RD_1LF0RF_1LG0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2022_02 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LA1LC_1LC0RD_1LC0LF_1LG0LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2022_03 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LA1LC_1RB0RD_1LB1LF_1LG---_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2022_04 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1LD0RF_1RG1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1RD0LF_1LG1LE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2022_05 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RC1LD_1RA0LG_1RF1RE_1LG0RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_0LC1RD_1LA0RG_1LF1LE_1RG0LC_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2022_06 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1RA0LG_1RF1RE_1LG0RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1RD_1LA0RG_1LF1LE_1RG0LC_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2022_07 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LA_1RA1LE_---1LF_1LC0LG_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2022_08 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1RG_1RA1RF_0RA---_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1LG_1LA1LF_0LA---_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2022_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1RG_1RF1LF_1RA0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1LG_1LF1RF_1LA0LD_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2022_10 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_1LB0LD_---0RF_1RB1RC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1LE0RD_1RB0RD_---0LF_1LB1LC_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2022_11 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LC_0RA1LC_1LF1RG_1RF1RD_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RC_0LA1RC_1RF1LG_1LF1LD_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2022_12 : ~halts (TM_from_str "1RB0RE_1RC0RE_0LD0RD_1LA1RD_1LG1RF_1RE---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_0RD0LD_1RA1LD_1RG1LF_1LE---_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_2022_13 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LC_1RE0LC_1RE0RF_1RA1RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RC_1LE0RC_1LE0LF_1LA1LD_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2022_14 : ~halts (TM_from_str "1RB0RF_0RC0LB_0LD1RE_1LB1RD_0RA1RE_1RG---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_0RD1LE_1RB1LD_0LA1LE_1LG---_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2022_15 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE---_1LE1RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE---_1RE1LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2022_16 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE1RG_0LA0LE_1LE1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE1LG_0RA0RE_1RE1LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2022_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1RC_1LE0LD_0RA1LC_1LA1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1LC_1RE0RD_0LA1RC_1RA1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_2022_18 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LD1LC_1LE0RG_1RA0LC_---0RG_0RA1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2022_19 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1RC_0RB0LD_1RA---_0LA1RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1LC_0LB0RD_1LA---_0RA1LG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2022_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RB0LD_0RE0LD_1LB---_0RD0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LB0RD_0LE0RD_1RB---_0LD0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2022_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RB0LD_0RE0LD_1LB---_0RD0RG_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LB0RD_0LE0RD_1RB---_0LD0LG_1RC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2022_22 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RC0RA_0RG1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LC0LA_0LG1LA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2022_23 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA0RG_1RA---_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0LG_1LA---_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2022_24 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_0RE1RG_0LA1RE_1LC1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_1RA0RC_0LE1LG_0RA1LE_1RC1LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C [1] [0] [1] [1] 5000%N. Qed.
