(* BEC7_169.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 169) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_169_00 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LG1LD_0RB1RA_1RG1LF_---1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_0RG1RD_0LB1LA_1LG1RF_---1RA_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_169_01 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RC_0LA1LD_1RG0LF_0RE0LC_1LG0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_169_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RC_0LA1LD_0RD1LB_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_169_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LC1RD_1LA0RG_1LF1LE_1RG0LC_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_169_04 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LC0LF_0LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_169_05 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF0LG_1LA0RB_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_169_06 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF1LG_1LA0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_169_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RA0LE_1RB1LF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_169_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_0LA0RG_1RF1LA_1LF0LA_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_169_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RG_1LA0RF_0LA1LD_1RD1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD1LG_1RA0LF_0RA1RD_1LD1LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_169_10 : ~halts (TM_from_str "1RB0LF_0LC0LD_1LE1LD_1LB0RG_1RF1LE_0RA0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_169_11 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_0LE1LB_1RC---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_169_12 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RD_0RE1LF_0RF1RE_1LG0LA_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LD_0LE1RF_0LF1LE_1RG0RA_1RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_169_13 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD1LC_1RE1LD_0LA0RE_0LB1LE_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_169_14 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1LD_0LB0RD_0LA1LG_1LA---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_169_15 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD---_1RE1RA_1LA0RG_0LA1LE_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_0RD---_1LE1LA_1RA0LG_0RA1RE_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_169_16 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0LD_0LC1LB_0RF1RD_0RG---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0RD_0RC1RB_0LF1LD_0LG---_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_169_17 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA0LE_1LF0RF_1LG1RE_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_169_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0LG_0RB1RA_1LA0LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_169_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_0RB1LB_0RG1RA_1LA1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_169_20 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RF1LD_1RE0LC_0RB1RD_1LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_169_21 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LC0LG_1LE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_169_22 : ~halts (TM_from_str "1RB0LF_1RC1LA_0LC0RD_1RE1LD_0LB0RE_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_169_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1RD0LA_1LG1LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_169_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD0LG_1LB0LB_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
