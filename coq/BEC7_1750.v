(* BEC7_1750.v — 11 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1750) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1750_00 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1LC_0LE0RC_1RF0LD_0RF1LG_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1750_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1RD_1LE1RD_1LF0LE_0RA0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1LD_1RE1LD_1RF0RE_0LA0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1750_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD1RC_0RE0LD_0LC1RF_0RB---_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD1LC_0LE0RD_0RC1LF_0LB---_0RD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1750_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD1RC_0RE0LD_0LC1RF_0RB---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD1LC_0LE0RD_0RC1LF_0LB---_1LD1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1750_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_0LA0RC_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_0RA0LC_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1750_05 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RE0LD_0LC1RF_1LB0RD_1RE0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LE0RD_0RC1LF_1RB0LD_1LE0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1750_06 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LF1LD_1RE1LD_1RC0RE_0LA0RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1750_07 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LC_0LE0RG_1LF0LE_0RF0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LD0RC_0RE0LG_1RF0RE_0LF0LB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1750_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD---_1LB1RD_1LF0LD_1RG1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1750_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LC_1RA0RE_1LC1RE_1LD1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD0RC_1LA0LE_1RC1LE_1RD1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1750_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD1RE_0LE1RA_1LF0LE_1RA1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0LD1LE_0RE1LA_1RF0RE_1LA1RC_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;0;1;0] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.
