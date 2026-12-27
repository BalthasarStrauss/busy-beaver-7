(* BEC7_200.v — 21 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 200) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_200_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RE1LC_1RB0RA_0RG0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RC_1LE1RC_1LB0LA_0LG0RG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_200_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_---0RF_0LG0RA_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_0RG0LA_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_200_02 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RC_0RB1LE_1LD0LE_0RG0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LC_0LB1RE_1RD0RE_0LG0LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_200_03 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0RG_1LE0LD_1RA0RF_0RE0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0LG_1RE0RD_1LA0LF_0LE0RC_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_200_04 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0LA_1LE0LD_1RA0RF_0RE0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0RA_1RE0RD_1LA0LF_0LE0RC_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_200_05 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD1RF_1LE1RD_0LE1LA_0LA---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD1LF_1RE1LD_0RE1RA_0RA---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_200_06 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RC_0LD0LE_1LF0RE_1RA0LF_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LC_0RD0RE_1RF0LE_1LA0RF_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_200_07 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RD_0RE0RG_1LF---_1LB1RF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LD_0LE0LG_1RF---_1RB1LF_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_200_08 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RC_0LE0LD_0RA0LF_1RA1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LC_0RE0RD_0LA0RF_1LA1RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_200_09 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0LE_1LE0LE_1RF0LC_0RA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0RE_1RE0RE_1LF0RC_0LA0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_200_10 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0RA_1RF0LE_0LB---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LA_1RE0LA_1LF0RE_0RB---_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_200_11 : ~halts (TM_from_str "1RB1RG_1LC0LG_0RE1LD_0LC0RF_1LF1RE_0RA0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_0LE1RD_0RC0LF_1RF1LE_0LA0RF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_200_12 : ~halts (TM_from_str "1RB1RG_1LC0LG_1LG1RD_1RC1LE_0RA0RF_---0RD_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_1RG1LD_1LC1RE_0LA0LF_---0LD_1LF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_200_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD1RC_0LE0LD_1RF1LF_0RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD1LC_0RE0RD_1LF1RF_0LA0RD_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_200_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LB_0RD0RB_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RB_0LD0LB_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_200_15 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1LE1LC_0LF0RA_1RD---_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1RE1RC_0RF0LA_1LD---_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_200_16 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0LD_0RF1RC_1RF0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0RD_0LF1LC_1LF0LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_200_17 : ~halts (TM_from_str "1RB1RG_1RC1LA_1LD1RC_0LE0LD_1RE0RF_1LD1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RA_1RD1LC_0RE0RD_1LE0LF_1RD1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_200_18 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD0RC_1LG0LE_0RF1LE_---1LG_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_200_19 : ~halts (TM_from_str "1RB1RG_1RC1RB_0RD---_1LE0RD_0LE0LF_1RA1LF_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_0LD---_1RE0LD_0RE0RF_1LA1RF_0RG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_200_20 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0LC_0LE1LC_0RA---_1LF1RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0RC_0RE1RC_0LA---_1RF1LG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.
