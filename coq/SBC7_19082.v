(* SBC7_19082.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19082) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19082_00 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1LD_0LE0LC_1RA1RC_0RB0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19082_01 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_0LE0LC_0RA0RG_0LE0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19082_02 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_0LE0LC_0RA0RG_0LE1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19082_03 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_0LE0LC_0RA0RG_0LE1RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19082_04 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RE0LB_1RG0RF_0RA---_0LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_19082_05 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LF1LD_0LE0LC_1LC0LG_0RG---_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LE_1RF1RD_0RE0RC_1RC0RG_0LG---_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19082_06 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RD0LC_1LD0LE_1RF0LC_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19082_07 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RD1LB_0RB---_0RA1RG_0RG1LB_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19082_08 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19082_09 : ~halts (TM_from_str "1RB0RF_0LC1RF_0LA1LD_0RE0LD_1LC1RA_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19082_10 : ~halts (TM_from_str "1RB0RF_0LC1RF_0LA1LD_0RE0LD_1LC1RA_0RE0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19082_11 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LD0RD_0RE0LD_1LB1RA_0RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19082_12 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE1LD_1LB1RA_0RD0LE_0RD0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19082_13 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD1LB_0RE0LA_1LB1RC_0RG0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_19082_14 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RE1LD_1LB0RF_0RA---_1LA0LG_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_1LE1RD_1RB0LF_0LA---_1RA0RG_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
