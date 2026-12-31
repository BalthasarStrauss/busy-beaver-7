(* SBC7_14577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14577_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RD0RA_0RB1LE_0LF---_1RG0LD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14577_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14577_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14577_03 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14577_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14577_05 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14577_06 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14577_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14577_08 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14577_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14577_10 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_1RA0LC_0LD1LG_1LD1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1RE0LD_1LA0RC_0RD1RG_1RD1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14577_11 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0RD_1LE0LD_0LF0RA_0RG0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0LD_1RE0RD_0RF0LA_0LG0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14577_12 : ~halts (TM_from_str "1RB0RB_1LC1RG_---0LD_1LE1RB_1RE1RF_1LD0LB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14577_13 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1LD_1LE0LC_1LF0RB_0RA---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1RD_1RE0RC_1RF0LB_0LA---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14577_14 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1LD_1LE0LC_1LF0RB_0RE---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1RD_1RE0RC_1RF0LB_0LE---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
