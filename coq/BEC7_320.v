(* BEC7_320.v — 19 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 320) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=10 *)
Lemma bec7_320_00 : ~halts (TM_from_str "1RB1RF_0LC1LB_0RE1LD_0LB0LD_0RA0RG_1RA1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_0LE1RD_0RB0RD_0LA0LG_1LA1LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_320_01 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RA1RD_1LE0RD_0LE1LC_0RB0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LA1LD_1RE0LD_0RE1RC_0LB0LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_320_02 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1LE---_0RC1LE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1RE---_0LC1RE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_320_03 : ~halts (TM_from_str "1RB1RF_1LC---_0LC0LD_1RE1LD_1RF0RF_1RG1RA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0RC0RD_1LE1RD_1LF0LF_1LG1LA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_320_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC1LB_0LF1LG_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC1RB_0RF1RG_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_320_05 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RD1RE_0RA0LE_1LF0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LD1LE_0LA0RE_1RF0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_320_06 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD1LA_0RG1LE_1RC0LE_0RD0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD1RA_0LG1RE_1LC0RE_0LD0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_320_07 : ~halts (TM_from_str "1RB1RG_0LC1LF_0RE1LD_1LC0LD_1LG0RB_1LE---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RF_0LE1RD_1RC0RD_1RG0LB_1RE---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_320_08 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RA_1LE0RE_1RF0LE_0RC1RF_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LA_1RE0LE_1LF0RE_0LC1LF_1RF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_320_09 : ~halts (TM_from_str "1RB1RG_0RC0RB_1RD0RA_1LE1RD_0LF0LE_1LG1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LB_1LD0LA_1RE1LD_0RF0RE_1RG1RD_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_320_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_0RE0LB_1LF---_1RG1RD_0RA0RF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;0;1] [0;0;1] [0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_320_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE0RF_1RA1RF_0RD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE0LF_1LA1LF_0LD0RG_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_320_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_0LE0LD_0RA0LA_0RA1RE_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_0RE0RD_0LA0RA_0LA1LE_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D E [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_320_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_---0LD_1LE0LE_1RF1LD_1RA0RF_0LF0RA") c0.
Proof. solve_bec7_vm 1000%N 2%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_320_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LC_0LE0RA_1RB1LF_1LC0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1LD0RC_0RE0LA_1LB1RF_1RC0LD_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_320_15 : ~halts (TM_from_str "1RB1RG_1RC1LA_1LD1RC_0LE0LD_1RF0RG_1RE---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RA_1RD1LC_0RE0RD_1LF0LG_1LE---_1RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_320_16 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RF_0LD1LE_1LG1LB_0RC1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD0LF_0RD1RE_1RG1RB_0LC1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_320_17 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD---_1LF1LE_1RE0LD_1RG1LD_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_320_18 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1RC_1LE0LD_0RB0RF_0RA0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1LC_1RE0RD_0LB0LF_0LA0RC_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
