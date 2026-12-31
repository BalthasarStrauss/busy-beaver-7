(* SBC7_13068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13068) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13068_00 : ~halts (TM_from_str "1RB---_0LC1RD_0RF0RD_0LE0RA_1RC0LG_1LD1RE_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13068_01 : ~halts (TM_from_str "1RB---_0LC1RD_1RG0RD_1LE1RF_0LF0RC_0RB0LG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13068_02 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RB0LF_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13068_03 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1RC_0RG1LE_0LF0RF_1LB1RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13068_04 : ~halts (TM_from_str "1RB---_0LC1RE_1RE0LD_1RE1LF_0RF1LC_1LG0RB_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE0RD_1LE1RF_0LF1RC_1RG0LB_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13068_05 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13068_06 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1LC_1RE1RF_1RB0LA_0RE0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13068_07 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1LC_1RE1RF_1RB0RD_0RG0RE_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13068_08 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0RB_1LB1RG_0RC0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13068_09 : ~halts (TM_from_str "1RB---_0LC1RF_1RB0LD_0LE1LD_1RA1RF_1RC0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13068_10 : ~halts (TM_from_str "1RB---_0LC1RG_0LD1RC_1RF0RE_1LB0LG_1RA1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110001 d1=110010 d1a=- *)
Lemma sbc7_13068_11 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1RC_1LE0LB_1RF0RG_0RA0RF_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D A [0] [0] [0;1;0] [0] [1;1;0;0;0;1] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13068_12 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC0RB_0RF1RG_1LD1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_13068_13 : ~halts (TM_from_str "1RB---_0LC1RG_1LG0LD_1LE0RF_0LF1LE_1RA0LG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RG0RD_1RE0LF_0RF1RE_1LA0RG_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13068_14 : ~halts (TM_from_str "1RB---_0LC1RG_1RA0LD_0LC0LE_0RF1RE_1LB0RG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
