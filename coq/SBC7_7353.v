(* SBC7_7353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7353_00 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LB_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7353_01 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LB_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_7353_02 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD1RF_1LA0LE_0LE1LD_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_7353_03 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD1RF_1LA0LE_0LE1LD_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_7353_04 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD1RF_1LA0LE_0LE1LD_0RB0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_7353_05 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD1RF_1LA0LE_0LE1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_7353_06 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD1RF_1LA0LE_1LC1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7353_07 : ~halts (TM_from_str "1RB1LB_1RC1RC_0LA0RD_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7353_08 : ~halts (TM_from_str "1RB1LB_1RC1RC_0RD0LF_1RE0RA_1LC1RA_1LD1LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7353_09 : ~halts (TM_from_str "1RB1LB_1RC1RC_0RD0LF_1RE0RA_1LC1RG_1LD1LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7353_10 : ~halts (TM_from_str "1RB1LB_1RC1RC_0RD0LF_1RE0RA_1RF1RA_1LD1LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7353_11 : ~halts (TM_from_str "1RB1LB_1RC1RC_0RD0LG_1RE0RA_0RF1RA_1LB---_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7353_12 : ~halts (TM_from_str "1RB1LB_1RC1RC_0RD0LG_1RE0RA_1LF1RA_---0LG_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7353_13 : ~halts (TM_from_str "1RB1LB_1RC1RC_0RD0LG_1RE0RA_1RF1RA_0LG---_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7353_14 : ~halts (TM_from_str "1RB1LB_1RC1RC_0RD0LG_1RE0RA_1RF1RA_1LB---_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
