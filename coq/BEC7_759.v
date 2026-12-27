(* BEC7_759.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 759) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_759_00 : ~halts (TM_from_str "1RB1RD_0RC1LF_0RD---_1LE0RC_0RA1LA_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RF_0LD---_1RE0LC_0LA1RA_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_759_01 : ~halts (TM_from_str "1RB1RD_0RC1LG_0RD---_1LE0RC_0RA1LF_0LE0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RG_0LD---_1RE0LC_0LA1RF_0RE0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_759_02 : ~halts (TM_from_str "1RB1RD_0RC1RD_0LC1LA_0RE0RG_0RF1RE_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LD_0RC1RA_0LE0LG_0LF1LE_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_759_03 : ~halts (TM_from_str "1RB1RD_0RC1RF_0RD0RE_1LE0RD_0LE1LA_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_0LD0LE_1RE0LD_0RE1RA_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_759_04 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RG0RE_1RF0RE_1LB1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LG0LE_1LF0LE_1RB1LE_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_759_05 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA1LD_1RE0LB_---0RF_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA1RD_1LE0RB_---0LF_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_759_06 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LC0LD_1RA0LE_0RF1LD_1RG---_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RC0RD_1LA0RE_0LF1RD_1LG---_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_759_07 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LG0RA_1LE---_1LF1RE_0LG0LF_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RG0LA_1RE---_1RF1LE_0RG0RF_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_759_08 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0RG_---1LE_1LA1LD_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_759_09 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA0RB_1LE1RG_0RA0LF_0LE1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LC_0RA0LB_1RE1LG_0LA0RF_0RE1RD_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_759_10 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LG0LF_---1LD_0RB1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_759_11 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LA_0RD0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_759_12 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1RG0LD_1LE0LE_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_759_13 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LB---_1RA0RE_1LF1RE_0RG0LF_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RB---_1LA0LE_1RF1LE_0LG0RF_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_759_14 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_---1RG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_---1LG_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_759_15 : ~halts (TM_from_str "1RB1RE_0LC---_0RE1LD_1LC0LD_1RA1RF_1LG0RF_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0LE1RD_1RC0RD_1LA1LF_1RG0LF_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_759_16 : ~halts (TM_from_str "1RB1RE_0LC---_1LF1RD_0LA0RE_1LF0RA_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1RF1LD_0RA0LE_1RF0LA_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_759_17 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RE1LD_0LC0LD_1RA1RF_0RG---_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LF_0LE1RD_0RC0RD_1LA1LF_0LG---_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_759_18 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RA0LB_1LC0RE_1RD1RF_0LA0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_1LA0RB_1RC0LE_1LD1LF_0RA0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_759_19 : ~halts (TM_from_str "1RB1RE_0RC1RD_0LC1LA_0RB1LF_1LC0RE_0RG1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_0RC1RA_0LB1RF_1RC0LE_0LG1LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_759_20 : ~halts (TM_from_str "1RB1RE_0RC1RD_0LD---_1LE0RD_0RA0LF_0LB1LG_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_759_21 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_1LE0LD_0RF0RG_1RA1RE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD1LC_1RE0RD_0LF0LG_1LA1LE_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_759_22 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF0RD_0LG1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF0LD_0RG1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_759_23 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD1LC_1RA1LE_1LF0LA_1LG0LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_759_24 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RE0LD_0LC1LB_0RB1RA_1RB1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LE0RD_0RC1RB_0LB1LA_1LB1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [0] [0] [0;1] [0;1] 5000%N. Qed.
