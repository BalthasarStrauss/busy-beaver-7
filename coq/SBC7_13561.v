(* SBC7_13561.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13561) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_13561_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA1RF_1RD1RE_1LB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13561_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA1RG_1RF---_1RD1RF_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13561_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1RD_1LA0RF_0LA---_1RC1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13561_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1RD_1LA1RG_1LF---_1RD0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13561_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LE_1LA1LD_1RG0RF_1RB0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RE_1RA1RD_1LG0LF_1LB0RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13561_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LE_1LA1LD_1RG0RF_1RB0LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RE_1RA1RD_1LG0LF_1LB0RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13561_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_---0RF_1LB0LF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_---0LF_1RB0RF_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13561_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_---0RF_1RB0LA_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_---0LF_1LB0RA_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13561_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_---0RF_1RB0LF_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_---0LF_1LB0RF_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13561_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13561_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13561_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13561_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0RC_0RG0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13561_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0RC_1LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13561_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0RC_1LB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
