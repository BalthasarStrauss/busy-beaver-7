(* SBC7_14420.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14420) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_14420_00 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RF0LD_0LE0LC_1LA0RC_1RB0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0LF0RD_0RE0RC_1RA0LC_1LB0RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14420_01 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RF0LD_0RE0LA_0LF0RG_1RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14420_02 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RF0LD_0RE0LA_0LC0RG_0RB1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14420_03 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RF0LD_0RE0LA_0LF0RG_1RG1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14420_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA0RE_1RF1RC_0RA1LG_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_14420_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE0RD_1RF0LA_0RA1RC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_14420_06 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE0RD_1RF0LA_0RA1RC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_14420_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE0RD_1RF0LA_0RA1RC_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_14420_08 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE0RD_1RF0LA_0RA1RC_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_14420_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE0RD_1RF0LA_0RA1RC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_14420_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA0LD_1LA---_1RF0LG_0RG0RA_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14420_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA0LD_1RE1LB_0RF1LF_0RB0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0RA0RD_1LE1RB_0LF1RF_0LB0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A C [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14420_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA0RD_---0LE_1RF1RC_0RB0RF_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14420_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA0RD_---0LE_1RF1RC_0RB0RG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14420_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LD0LC_1LA1LF_0RB1RE_0LA1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0RD0RC_1RA1RF_0LB1LE_0RA1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;1] [0] [0;1;1;0] [1;1;1;0] [1;1;1;0] [1] [0;1;0] 15000%N. Qed.
