(* BEC7_2073.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2073) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2073_00 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD0RG_0RA1LA_1LF0RE_0LF0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LE_1RD0LG_0LA1RA_1RF0LE_0RF0RD_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2073_01 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF0RG_1LD1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF0LG_1RD1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2073_02 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_0LA1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_0RA1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2073_03 : ~halts (TM_from_str "1RB1RC_1LC---_0RG1RD_1RA1RE_1LF0RE_0LF1LD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0LG1LD_1LA1LE_1RF0LE_0RF1RD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=110 *)
Lemma bec7_2073_04 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_1RF0RE_0RA1LE_1RG---_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0RB_1LF0LE_0LA1RE_1LG---_0RE0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E [1] [1] [1;1;0] [1;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2073_05 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA0LE_0LF0RF_1RE1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2073_06 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RD0LC_0LE0RA_1RF1LB_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LD_1LD0RC_0RE0LA_1LF1RB_1LG---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2073_07 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RA1RD_1LE1RD_1LC0LE_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_0LA1LD_1RE1LD_1RC0RE_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2073_08 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA1LD_1RA0RE_1LF0RE_0LF1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LA1RD_1LA0LE_1RF0LE_0RF1RD_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2073_09 : ~halts (TM_from_str "1RB1RC_1LC1RB_0RD0LC_0LB1RE_0RF---_1LB0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LB_0LD0RC_0RB1LE_0LF---_1RB0LG_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2073_10 : ~halts (TM_from_str "1RB1RC_1LC1RB_0RD0LC_0LB1RE_0RF---_1RG0RF_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LB_0LD0RC_0RB1LE_0LF---_1LG0LF_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2073_11 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RA1LC_1RE0RG_0RF0LA_1LB1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RB_1LA1RC_1LE0LG_0LF0RA_1RB1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2073_12 : ~halts (TM_from_str "1RB1RD_0LC1RC_1LA0RC_1RG1LE_---0LF_0LG1LD_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2073_13 : ~halts (TM_from_str "1RB1RD_0RC1RF_1RD---_1LE0RD_0LE1LA_0RG0RD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_1LD---_1RE0LD_0RE1RA_0LG0LD_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2073_14 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LC0LD_1LE0RG_1LF0LF_1RF1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RC0RD_1RE0LG_1RF0RF_1LF1RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2073_15 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LA0RD_0RC0LE_0RA0LF_---1LC_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2073_16 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE---_1LF0LF_1LA1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_2073_17 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE0LG_1LB1LF_---0RD_1LD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2073_18 : ~halts (TM_from_str "1RB1RD_1RC1RD_1RD0RF_1LE0RD_0LE0LA_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LD_1LD0LF_1RE0LD_0RE0RA_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2073_19 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RB_1LE0LA_---0LF_0LE1LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA0LB_1RE0RA_---0RF_0RE1RC_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2073_20 : ~halts (TM_from_str "1RB1RE_0LC---_1LD0LC_0RA1LC_1RD0RF_1RG0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1RD0RC_0LA1RC_1LD0LF_1LG0LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2073_21 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LE_1LE0LD_0RA1RF_1LD1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD0RE_1RE0RD_0LA1LF_1RD1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2073_22 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0RE0RG_1LF0RE_0LF0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0LE0LG_1RF0LE_0RF0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_2073_23 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_1LE0RE_1RA0LD_0LG0RE_---1LF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [1;1] [0;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2073_24 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_1RA1LD_0RA0RF_1LG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_1LA1RD_0LA0LF_1RG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
