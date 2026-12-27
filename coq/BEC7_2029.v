(* BEC7_2029.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2029) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2029_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LC0LD_1RE1RB_1RD0LA_0RB1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RC0RD_1LE1LB_1LD0RA_0LB1LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2029_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LG1RD_1RE1LD_1RF0RE_0LB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2029_02 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD0LC_0RD0RE_1LF1RE_0LA0LB_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2029_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LG1LE_0RE1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2029_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_0RF1LC_1RB1LE_1LD0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2029_05 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RB_1RE1LC_1LF0RC_1LA0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2029_06 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_2029_07 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD---_1LA0RE_0RA1RF_1RD1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD---_1RA0LE_0LA1LF_1LD1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G E [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_2029_08 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD---_1RF0LE_1LA1RD_1RE0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD---_1LF0RE_1RA1LD_1LE0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G G [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2029_09 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD1RC_1LA0LD_0RF1LD_1RA0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD1LC_1RA0RD_0LF1RD_1LA0LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2029_10 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LE1LD_0LB0RG_1RF1LE_0RA0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2029_11 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RE1LD_0LE0LD_0RB0RF_0LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_1LE1RD_0RE0RD_0LB0LF_0RG0LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2029_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_0RE1RF_1RA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_0LE1LF_1LA1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=11 *)
Lemma bec7_2029_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD1LD_1LE0LD_0RF0RD_1RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD1RD_1RE0RD_0LF0LD_1LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D E [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2029_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF---_1LA1RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF---_1RA1LG_1LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2029_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0RE1LD_1RF1LE_---1RG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0LE1RD_1LF1RE_---1LG_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2029_16 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RA1RF_0RG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LA1LF_0LG0LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2029_17 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1LG0LA_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1RG0RA_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_2029_18 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RF1LD_1RE0LD_0LB0RA_---0RG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LF1RD_1LE0RD_0RB0LA_---0LG_1LF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_2029_19 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD---_1LE0RD_0LE0LF_1LG1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD---_1RE0LD_0RE0RF_1RG1LG_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2029_20 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RC_0LD1LE_1RA1RG_0LE---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LC_0RD1RE_1LA1LG_0RE---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_2029_21 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RE1LA_---0LB_1RF1LE_0LG0RF_0RC1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2029_22 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RB_1LF0LE_0LD1LC_0LA1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0LB_1RF0RE_0RD1RC_0RA1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2029_23 : ~halts (TM_from_str "1RB1RC_0LA1RF_1LD0RC_0LD0LE_1LA1LE_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LF_1RD0LC_0RD0RE_1RA1RE_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_2029_24 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD0RA_1LE0RG_1LF0LF_1LB1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_0LD0LA_1RE0LG_1RF0RF_1RB1RA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.
