(* BEC7_1732.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1732) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1732_00 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RG_1LE0RB_0RA1LF_0LE1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LG_1RE0LB_0LA1RF_0RE1LA_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [0;1] [1;1] [1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1732_01 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LD1LA_1RE0LD_0RE0RF_---1RG_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1732_02 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LE0LD_1RA---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1732_03 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LD1LA_1RE---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1732_04 : ~halts (TM_from_str "1RB0LB_1LC1RB_1LD0LC_0RE1RA_0RF1RE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LB_1RD0RC_0LE1LA_0LF1LE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1732_05 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RC_0LA1LD_1RG1LF_1LC0LG_0RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1732_06 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RG0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LG0RC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1732_07 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RG_0LF1LE_0LA0LD_0RA---_0RC0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1732_08 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA---_1LB1LE_1RF1LE_0RG0RF_0LD1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1011 *)
Lemma bec7_1732_09 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LA0RD_1LB1RE_1RD0RF_1RG1LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1RA0LD_1RB1LE_1LD0LF_1LG1RE_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E A (@nil Sym) (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1732_10 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0RD_0LE1LG_1LC1LF_0RB1RA_1LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1732_11 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0LG_1RE1LD_0LF0RE_1RD1LA_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1732_12 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1LG_1LE1LB_0LA0LF_1LC---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1732_13 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RD0LG_1RE1LD_1RF0RE_0LB1RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1732_14 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0LE_0RE0LD_1RF1RA_1LA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0RE_0LE0RD_1LF1LA_1RA1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1732_15 : ~halts (TM_from_str "1RB0LC_1RC1LF_1RD1LG_0LE0RD_1RB0LB_---0LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1732_16 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD0RG_1LE0RD_0LE1LF_1RB0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD0LG_1RE0LD_0RE1RF_1LB0LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1732_17 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD1RG_1LE0RD_0LE1LF_1RB0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD1LG_1RE0LD_0RE1RF_1LB0LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1732_18 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LE1LD_1LA1LF_0RB1RA_0RC1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1732_19 : ~halts (TM_from_str "1RB0LD_1LC1LD_1LA1LB_0LG0RE_0LB1RF_0RE0RF_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1732_20 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1732_21 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RF_0LE1LD_1RA0LC_0RG---_0LC1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1732_22 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_1RE1RD_1LF0LE_1LB0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1732_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LE_0LA1LC_0RG1RF_0RG---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RE_0RA1RC_0LG1LF_0LG---_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1732_24 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LA1LC_0LF1RA_1RC1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RA1RC_0RF1LA_1LC1LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
