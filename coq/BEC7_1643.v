(* BEC7_1643.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1643) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1643_00 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1RF_1LA0LG_1LF1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1643_01 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LG0RF_1LA0RD_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1643_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_1RE0LE_1LF1RC_1LG0RD_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1643_03 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_0RE0RB_1LA1RE_1RG1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_0LE0LB_1RA1LE_1LG1RA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1643_04 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RD_1LA1RE_1RF0RG_0RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LD_1RA1LE_1LF0LG_0LC1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1643_05 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RF_1LE0RG_---1LA_1LG0RD_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LF_1RE0LG_---1RA_1RG0LD_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1643_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA0RA_0RE1RF_---1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA0LA_0LE1LF_---1LG_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1643_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LB0RF_---0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RB0LF_---0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1643_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RB_1LD1RF_1LB0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LB_1RD1LF_1RB0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1643_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RB_1LD1RF_1LG0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LB_1RD1LF_1RG0LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1643_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LF_0RF0RD_1RG0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RF_0LF0LD_1LG0LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1643_11 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LE_1RB1RF_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RE_1LB1LF_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1643_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF0LG_1RB1RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF0RG_1LB1LF_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1643_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RF1RE_1RF0RB_1RG0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LF1LE_1LF0LB_1LG0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1643_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_1LC1RE_1RF0RC_1RB1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_1RC1LE_1LF0LC_1LB1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1643_15 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LD0LC_0RE0RG_1RD1RF_1RB---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_0RD0RC_0LE0LG_1LD1LF_1LB---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1643_16 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD0RE_0LA0LD_0RF1RF_0RG1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD0LE_0RA0RD_0LF1LF_0LG1LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1643_17 : ~halts (TM_from_str "1RB0LB_0RC1RB_0LD1LD_1RE0LD_1LC0RF_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LB_0RD1RD_1LE0RD_1RC0LF_0LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1643_18 : ~halts (TM_from_str "1RB0LB_1LA0RC_1LD0RD_1RE0LD_0RF1RE_1LC1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1643_19 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LF1LD_1RE1LD_0RC0RE_0LG1RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1643_20 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD1LA_1RE0LD_0RE1RF_1LC1RG_---1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1643_21 : ~halts (TM_from_str "1RB0LB_1RC0LB_1RD0RC_1LD1RE_0LG1LF_0LA1LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1643_22 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0RD_0RE---_1RF1RG_1LG1RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1LD0LD_0LE---_1LF1LG_1RG1LE_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G A [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1643_23 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LA0RD_0RD1RE_1LA1LF_1RD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1643_24 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD1LG_1LA0LE_---0LF_0RF0RC_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
