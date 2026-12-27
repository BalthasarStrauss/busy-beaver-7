(* BEC7_1547.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1547) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1547_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_1RC0LE_0LA1LC_1RC1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LF_1LC0RE_0RA1RC_1LC1LB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1547_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RC_1LA0RC_0LF1LD_---0LE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LC_1RA0LC_0RF1RD_---0RE_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1547_02 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_0LE1RB_0RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1547_03 : ~halts (TM_from_str "1RB0LF_0LC0LF_1LD1LB_1LE0LB_1RD---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1547_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LE1LD_1LC---_1LF1RF_1LA0RC_0RB0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_1547_05 : ~halts (TM_from_str "1RB0LF_0LC1RD_0LF0RD_1RE0RC_1RC---_1LC0LG_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G D E [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1547_06 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1LD_0LE0RD_0RB---_0LG1LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1547_07 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RC_1RE1LA_1RC1LE_1LD0LG_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1547_08 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD1LC_0LE0RD_0RC1LA_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1547_09 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_1LC0LB_1RA---_1RG0LF_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1547_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LC_1RD1LE_---1RF_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1547_11 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LD0LD_1RE1LC_0RF0RE_---1RG_1RA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=1 *)
Lemma bec7_1547_12 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LF0LD_1RE0LD_0RE0RB_1LG---_1LA0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1547_13 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LD0LC_0RD1RE_0RF1RB_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1RD0RC_0LD1LE_0LF1LB_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1547_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=11 *)
Lemma bec7_1547_15 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0RC_0LE0LC_1LA1LF_1LG1LE_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C D [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1547_16 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1RC_1LE0RC_1RB0LF_0LA1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD1LC_1RE0LC_1LB0RF_0RA1RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1547_17 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_0RE0RD_0LF1LC_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1547_18 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RD1LC_0LE0RD_0RC1LF_0LA1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1547_19 : ~halts (TM_from_str "1RB0LG_0LC0LG_1LD1LB_1LE0LB_0LF---_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1547_20 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_1RE---_0RF0RE_0LB1RD_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1547_21 : ~halts (TM_from_str "1RB0LG_0LC1LE_0LD0RC_1RE1RF_1RC1LE_1LA0LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1547_22 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE---_0LF1LD_1LA1RF_0LF0RA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F A (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [0;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1547_23 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LF_0LE1LA_1RC1LE_1RB1LF_1RE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1547_24 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RD_1LA---_0RF1RE_1LD0RF_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0LD_1RA---_0LF1LE_1RD0LF_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
