(* SBC7_20248.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20248) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0011 d1a=1 *)
Lemma sbc7_20248_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LF0LD_1LA0LG_0RB1RA_1LD0RE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [0;1] [1] [0;1;1;1] [0;0;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20248_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RB1LD_0LE0LC_1RF1LD_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20248_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RB1LD_0LE0LC_1RF1RG_0RA0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20248_03 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RD0LD_1RE0LF_0RB0RG_1RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20248_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RF0LD_1RE0LF_0RB0RG_1RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20248_05 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LG0LD_1RA1LC_1RF---_0RG0LG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20248_06 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RF0LD_1LA1LC_0RF0LD_1RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20248_07 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RF0LD_1LA1LC_0RF0LD_1RB1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20248_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_---0LD_1LE1LG_1RB1RC_0RA0LD_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20248_09 : ~halts (TM_from_str "1RB1RE_1LC1RF_---0LD_1LE1LG_1RB1RC_0RA1LE_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20248_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA0LD_0LE0RD_1RC0LC_0RG---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20248_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA0LD_0LE1RC_1RC0LC_0RG---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20248_12 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_0LE0LG_0RA1LB_1LA0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_0RE0RG_0LA1RB_1RA0RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20248_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_0LE0LG_0RA1LB_1LA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_0RE0RG_0LA1RB_1RA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20248_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RB1LD_0LE0LG_0RA1LB_1LA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LB1RD_0RE0RG_0LA1RB_1RA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
