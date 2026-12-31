(* SBC7_17241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17241_00 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD0LD_0RE0LB_1RF0RE_1LD0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17241_01 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD0LD_0RE0LB_1RF1LC_1LD0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17241_02 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0LA1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17241_03 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RA0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17241_04 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RB0LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17241_05 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD0LD_0RE1LF_1LB1RC_0RC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17241_06 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD0LD_0RE1RB_1LB1RF_0LA1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17241_07 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD0LD_0RE1RB_1LB1RF_0RA0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17241_08 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD1LA_1RE---_1LF0RF_0RB0LA_0LF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17241_09 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD1LB_0RE0LA_1LB1LF_0RA---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17241_10 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1LA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17241_11 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RD1LB_0RE0LE_1LB1LF_0RA---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17241_12 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RE1LD_0LB0RE_0RF1LA_0RA---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17241_13 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RA1RD_1LE1RC_1RA0LF_1LE0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17241_14 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RE0LD_1LA---_0RF0LB_1LG0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LE_0LE0RD_1RA---_0LF0RB_1RG0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
