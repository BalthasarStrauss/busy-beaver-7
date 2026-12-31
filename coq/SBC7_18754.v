(* SBC7_18754.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18754) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18754_00 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LG0RD_1RE---_0LF0RA_1LA1RF_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18754_01 : ~halts (TM_from_str "1RB0LG_0LC1RE_---0LD_1LA0RE_1RF1RC_0RA1LG_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18754_02 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RC0LD_1LA---_1RF0RE_1LA0RG_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18754_03 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RE0LD_1LA1LA_1LF---_1RC0RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18754_04 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RE1LD_1LB0RB_0LF0LA_0RD1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1LE1RD_1RB0LB_0RF0RA_0LD1LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18754_05 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RE1LD_1LB0RF_0RD0LA_0LC0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1LE1RD_1RB0LF_0LD0RA_0RC0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18754_06 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RE1LD_1LB1LF_0RD0LA_0RF0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1LE1RD_1RB1RF_0LD0RA_0LF0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18754_07 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RE1LD_1LB1LF_0RD0LA_0RG---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1LE1RD_1RB1RF_0LD0RA_0LG---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18754_08 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18754_09 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18754_10 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RA1LD_1LE0RB_0LC0RA_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18754_11 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0RD1RE_0LE0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0LD1LE_0RE0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18754_12 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0RE1LB_0RD1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0LE1RB_0LD1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18754_13 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0RE1LB_0RD1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0LE1RB_0LD1RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18754_14 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1RD_0LD1LE_1LB0RB_0RE0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1LD_0RD1RE_1RB0LB_0LE0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
