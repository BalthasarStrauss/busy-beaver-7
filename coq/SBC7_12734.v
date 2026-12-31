(* SBC7_12734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12734_00 : ~halts (TM_from_str "1RB---_1LC1RC_1RD0RB_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12734_01 : ~halts (TM_from_str "1RB---_1LC1RD_0LF0RB_0RE0LG_0RB1RA_0LG1LF_1LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12734_02 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1RD_0RE0LD_1LF0RA_0RG0LB_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12734_03 : ~halts (TM_from_str "1RB---_1LC1RD_0RC0LD_1LE0RF_1RD0LB_1RG0LA_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0LC0RD_1RE0LF_1LD0RB_1LG0RA_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12734_04 : ~halts (TM_from_str "1RB---_1LC1RD_1LA0RC_0LE1LC_0LG0RF_1LE0LD_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RA0LC_0RE1RC_0RG0LF_1RE0RD_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12734_05 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RD_0RF0LB_1RD0RD_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12734_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0RE1LE_0LC0RA_1RG0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12734_07 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0LD_1LB1RG_0RF0LE_1RB0RA_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12734_08 : ~halts (TM_from_str "1RB---_1LC1RE_1RC1RD_1RE0LB_1LD1RF_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12734_09 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_0RA1RA_1LC0RF_1RB1RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12734_10 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_1LB1RA_1LC0RF_1RB1RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12734_11 : ~halts (TM_from_str "1RB---_1LC1RE_1RD1LC_1RA0LE_0RA0RF_0LG0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12734_12 : ~halts (TM_from_str "1RB---_1LC1RE_1RE0LD_0RE1RF_1LF0RA_0RG0RD_0LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12734_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE0LF_0RA0RC_0RG0LE_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12734_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RC1RG_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
