(* SBC7_19146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19146_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE0LD_0LC---_1LA0LA_0RD0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE0RD_0RC---_1RA0RA_0LD0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19146_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE0LD_0LC---_1LA0LA_0RD0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE0RD_0RC---_1RA0RA_0LD0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19146_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE0LD_0LC---_1LA0LA_1LE0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE0RD_0RC---_1RA0RA_1RE0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19146_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1LA1LC_0RA0RG_0LC0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_19146_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1LA1LC_0RA0RG_0LC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19146_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1LA1LC_0RA1RF_0LC0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19146_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1LA1LC_0RA1RG_0LC0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19146_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1LA1RD_0RA0RG_0LC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19146_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1LA1RD_0RA1RF_0LC0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_19146_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1LA1RD_0RA1RG_0LC0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19146_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RB0LD_1LB0LC_1RD1LA_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1LB0RD_1RB0RC_1LD1RA_1LG0LA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19146_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RB0LD_1LC0LD_0LF1RC_0RB0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19146_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RB0LD_1LC0LD_1LA1RG_0RB1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19146_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RB0LD_1LC0LD_1LA1RG_0RB1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19146_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RB0LD_1LC0LD_1LA1RG_0RB1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
