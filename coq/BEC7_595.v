(* BEC7_595.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 595) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_595_00 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD---_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LG_0RD---_1RE0LD_0RE0RF_1LA1LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_595_01 : ~halts (TM_from_str "1RB1RD_1RC0LE_0RD1RB_1LE1RF_1LB1LD_---0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0LD1LB_1RE1LF_1RB1RD_---0LG_1LF0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [0;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_595_02 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LC1LA_1LC0RD_0RG1RF_1LC1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RE_0RC1RA_1RC0LD_0LG1LF_1RC1LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_595_03 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF---_1LC1RG_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF---_1RC1LG_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_595_04 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA1RF_0LD1LB_1LD0RE_0RG---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA1LF_0RD1RB_1RD0LE_0LG---_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_595_05 : ~halts (TM_from_str "1RB1RE_0LC0RD_1LD0LB_0RA1LB_1RF---_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LD_1RD0RB_0LA1RB_1LF---_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C D [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_595_06 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1LC_0LA0RD_1LF0LB_1LG0RG_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_595_07 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD1RA_1LA0LD_0RG1RF_1LD1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD1LA_1RA0RD_0LG1LF_1RD1LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_595_08 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RA_0RE1RB_1RC1LF_1LG---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD0LA_0LE1LB_1LC1RF_1RG---_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_595_09 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD1RA_1LA0LD_1LD1RE_0RG1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD1LA_1RA0RD_1RD1LE_0LG1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_595_10 : ~halts (TM_from_str "1RB1RE_1LC0LA_---1LD_1RB0LD_0RF1RA_0RA1RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RA_---1RD_1LB0RD_0LF1LA_0LA1LG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_595_11 : ~halts (TM_from_str "1RB1RE_1LC0LA_1LD1LC_1RA0LF_1LD0RE_0LG1LB_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_595_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1RC_0LE0LD_0RF1RC_1RG0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1LC_0RE0RD_0LF1LC_1LG0RB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_595_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LC0LD_1RA1RF_1LD0RG_1LC0RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0RC0RD_1LA1LF_1RD0LG_1RC0LF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_595_14 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RD0RC_1RE1RC_1RF0LF_1LA1LE_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_595_15 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_0LD1LA_1LD0RE_0RC1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_0RD1RA_1RD0LE_0LC1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_595_16 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_1RA1LC_1LA0RF_1RA0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_1LA1RC_1RA0LF_1LA0LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_595_17 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA1LD_1LC0LD_1RF1RA_1LB---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1LA1RD_1RC0RD_1LF1LA_1RB---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_595_18 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_0RE1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_0LE1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_595_19 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF1LG_1LB0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_595_20 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_1LE0LD_0RA0RG_1LD---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_1RE0RD_0LA0LG_1RD---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_595_21 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD---_0LA1RD_1LF0RE_0LF1LA_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD---_0RA1LD_1RF0LE_0RF1RA_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_595_22 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA1RD_1LE0RD_0LE1LC_0RB1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA1LD_1RE0LD_0RE1RC_0LB1LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_595_23 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA0RD_1LE1RD_1LC0LE_0RB1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1LA0LD_1RE1LD_1RC0RE_0LB1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_595_24 : ~halts (TM_from_str "1RB1RF_0RC1LC_0RD1RE_1LE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RC_0LD1LE_1RE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.
