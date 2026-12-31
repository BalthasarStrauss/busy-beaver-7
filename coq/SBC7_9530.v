(* SBC7_9530.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9530) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9530_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RG0LD_1LE---_1RF0LB_1LC0RB_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1LG0RD_1RE---_1LF0RB_1RC0LB_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9530_01 : ~halts (TM_from_str "1RB1LE_1LC1LA_0RB0LD_0LE---_1RF0LB_1LE0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_0LB0RD_0RE---_1LF0RB_1RE0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9530_02 : ~halts (TM_from_str "1RB1LE_1LC1LA_0RB0LD_0LE---_1RF0LB_1LE0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_0LB0RD_0RE---_1LF0RB_1RE0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9530_03 : ~halts (TM_from_str "1RB1LE_1LC1LA_0RB1LD_1LB---_1RF0LB_0RA0RG_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_0LB1RD_1RB---_1LF0RB_0LA0LG_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9530_04 : ~halts (TM_from_str "1RB1LE_1LC1LA_0RB1LD_1LB0LG_1RF0LB_0RA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_0LB1RD_1RB0RG_1LF0RB_0LA0LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9530_05 : ~halts (TM_from_str "1RB1LE_1LC1LA_1LE1LD_1LB---_1RF0LB_0RA0RG_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1RE1RD_1RB---_1LF0RB_0LA0LG_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9530_06 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RB0LD_0LE---_1RF0LB_1LE0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1LB0RD_0RE---_1LF0RB_1RE0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9530_07 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RB0LD_0LE---_1RF0LB_1LE0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1LB0RD_0RE---_1LF0RB_1RE0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9530_08 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RB1LD_1LB---_1RF0LB_0RA0RG_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1LB1RD_1RB---_1LF0RB_0LA0LG_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9530_09 : ~halts (TM_from_str "1RB1LE_1LC1LC_0LA1RD_---0RE_0LF0RG_0RB0LC_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RC_0RA1LD_---0LE_0RF0LG_0LB0RC_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9530_10 : ~halts (TM_from_str "1RB1LE_1LC1LC_0RG0LD_1RE1LA_0RF---_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=101 *)
Lemma sbc7_9530_11 : ~halts (TM_from_str "1RB1LE_1LC1LC_1LD0LC_1LE0LG_1RF0LB_0RA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RC_1RD0RC_1RE0RG_1LF0RB_0LA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9530_12 : ~halts (TM_from_str "1RB1LE_1LC1LC_1RD1RC_0LA1RF_0LA1LF_0RG0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9530_13 : ~halts (TM_from_str "1RB1LE_1LC1LC_1RD1RC_0LA1RF_0LA1LF_1RG0RA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9530_14 : ~halts (TM_from_str "1RB1LE_1LC1LD_---1RD_0LF0RE_1LF1RB_0LA0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_---1LD_0RF0LE_1RF1LB_0RA0LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
