(* SBC7_2967.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2967) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2967_00 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB1LE_1LB0LG_1LC1RF_0RE0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0RB1RE_1RB0RG_1RC1LF_0LE0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2967_01 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB1LE_1LB0LG_1LG1RF_0RE0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0RB1RE_1RB0RG_1RG1LF_0LE0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2967_02 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB1RE_1RB1LD_0RF0RG_1RA1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2967_03 : ~halts (TM_from_str "1RB0LD_1RC1LA_0RD---_1LE1RG_1RF1LA_1RD0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_2967_04 : ~halts (TM_from_str "1RB0LD_1RC1LA_0RD0LD_1LE0RF_0LB1LG_1RC1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0LD0RD_1RE0LF_0RB1RG_1LC1LD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2967_05 : ~halts (TM_from_str "1RB0LD_1RC1LA_0RD0RE_1LB1RF_1RD0RE_0RA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_2967_06 : ~halts (TM_from_str "1RB0LD_1RC1LA_0RD0RE_1LE0RB_0LB0RF_---1RG_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0LD0LE_1RE0LB_0RB0LF_---1LG_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_2967_07 : ~halts (TM_from_str "1RB0LD_1RC1LA_0RD0RE_1LE0RB_0LB0RF_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0LD0LE_1RE0LB_0RB0LF_---1LG_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_2967_08 : ~halts (TM_from_str "1RB0LD_1RC1LA_0RD0RE_1LE0RB_0LB1RF_---1RG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0LD0LE_1RE0LB_0RB1LF_---1LG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2967_09 : ~halts (TM_from_str "1RB0LD_1RC1LA_0RD1LD_0RE0LC_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0LD1RD_0LE0RC_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2967_10 : ~halts (TM_from_str "1RB0LD_1RC1LA_0RD1LD_0RE0RC_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0LD1RD_0LE0LC_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2967_11 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA---_1LF1RE_0RA0RF_1RG1LA_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2967_12 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA---_1RE0LB_0RF1LG_1RA1RD_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2967_13 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA0LF_1RE0LB_1RC1LF_---0RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2967_14 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA0RE_1RE0LB_0RF1LG_1RA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
