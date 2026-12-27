(* BEC7_1693.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1693) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1693_00 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LB_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1693_01 : ~halts (TM_from_str "1RB1RA_1LB1RC_0LE0LD_---1LC_0LF1LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1693_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_0RF1RG_1LG---_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_0LF1LG_1RG---_1RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1693_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1RG_1LD0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1LG_1RD0LB_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1693_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1RG_1LE0RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1LG_1RE0LB_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1693_05 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0LE0LF_1RE0RA_---0LG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0RE0RF_1LE0LA_---0RG_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1693_06 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0LD1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0RD1LG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1693_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RB1LD_0LE0LD_0RF1RA_1RG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LB1RD_0RE0RD_0LF1LA_1LG---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1693_08 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F D [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1693_09 : ~halts (TM_from_str "1RB1RA_1RC0RA_0LC1LD_1RF0LE_0LD1LE_1RG---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_0RC1RD_1LF0RE_0RD1RE_1LG---_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1693_10 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1693_11 : ~halts (TM_from_str "1RB1RB_0LC0RF_0RD0LC_1LE1LA_1LC1RE_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LF_0LD0RC_1RE1RA_1RC1LE_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1693_12 : ~halts (TM_from_str "1RB1RB_0RC0LF_0RD1RA_1RE1LG_1LB1RD_1LE0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_0LD1LA_1LE1RG_1RB1LD_1RE0RB_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1693_13 : ~halts (TM_from_str "1RB1RB_0RC1RA_1LD0RF_1LE---_1LF0LE_0RG1LA_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LA_1RD0LF_1RE---_1RF0RE_0LG1RA_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1693_14 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RC_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LC_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1693_15 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LC0LD_1RE1LD_1RA1RF_---0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LB_0RC0RD_1LE1RD_1LA1LF_---0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1693_16 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA1RD_0RG0LE_1RC1LF_1RB0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LA1LD_0LG0RE_1LC1RF_1LB0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1693_17 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RE1LD_1LC0LD_1RB1RE_0RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_0LE1RD_1RC0RD_1LB1LE_0LA0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1693_18 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_0RG1LE_1RC0LE_0RG0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_0LG1RE_1LC0RE_0LG0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1693_19 : ~halts (TM_from_str "1RB1RC_1RC1RG_1RD1RA_1LE0RD_0LE0LF_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LG_1LD1LA_1RE0LD_0RE0RF_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1693_20 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RA0LD_0LE1LG_1LB---_0RB1LB_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1693_21 : ~halts (TM_from_str "1RB1RD_0RC---_1LC1RA_1RC1RE_1LF0RG_0LF0LD_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RC1LA_1LC1LE_1RF0LG_0RF0RD_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1693_22 : ~halts (TM_from_str "1RB1RD_1LC---_0LG0RA_0RE1RA_1RF0LC_1RC0RE_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0RG0LA_0LE1LA_1LF0RC_1LC0LE_0LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1693_23 : ~halts (TM_from_str "1RB1RD_1LC---_1LD0LC_0RA1LE_1LD1RF_0RG1RE_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1RD0RC_0LA1RE_1RD1LF_0LG1LE_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1693_24 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
