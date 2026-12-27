(* BEC7_387.v — 17 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 387) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_387_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RB1LD_1LE0LD_1RA1RC_0LB1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LB1RD_1RE0RD_1LA1LC_0RB1LA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_387_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_0LB1RE_1RF0RG_1LE0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_0RB1LE_1LF0LG_1RE0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_387_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_1LA0RA_---0LG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_1RA0LA_---0RG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_387_03 : ~halts (TM_from_str "1RB1RF_1RC0LE_0LD1LA_0LE1LC_1LB1LC_0RA0RG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_387_04 : ~halts (TM_from_str "1RB1RG_0LB1LC_0LD---_1RE1LD_1RD0RF_0RA1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_0RD---_1LE1RD_1LD0LF_0LA1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_387_05 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RD1LC_1RA0RE_0RF1RE_1LB1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1LD1RC_1LA0LE_0LF1LE_1RB1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_387_06 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LD1LB_1LE1LC_1RF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_387_07 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LE1LD_0LB---_1RF1LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_387_08 : ~halts (TM_from_str "1RB1RG_0RC0RG_1RD1LF_1LE1RD_0LF0LE_0RA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_1LD1RF_1RE1LD_0RF0RE_0LA1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_387_09 : ~halts (TM_from_str "1RB1RG_1LC---_1RD0LC_0RE1RD_1LF1RA_1LC0RC_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LD0RC_0LE1LD_1RF1LA_1RC0LC_0RG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_387_10 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RE0LD_0LC1RF_1LB0RD_1RE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LE0RD_0RC1LF_1RB0LD_1LE---_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_387_11 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE1LC_0RF---_1RG0RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE1RC_0LF---_1LG0LG_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_387_12 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0RF_1RA1RF_0RD0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RB_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_387_13 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF1RD_1LE0RD_0LE0LC_0RB1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF1LD_1RE0LD_0RE0RC_0LB1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_387_14 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD0LC_1LE1RF_1LC1RE_---0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD0RC_1RE1LF_1RC1LE_---0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_387_15 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RC_0LD0LE_0RA0LF_1LE1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD0LC_0RD0RE_0LA0RF_1RE1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_387_16 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD1RC_0LE0LD_1LF---_0RA0RG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD1LC_0RE0RD_1RF---_0LA0LG_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
