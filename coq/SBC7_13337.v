(* SBC7_13337.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13337) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_13337_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA1LD_1LA---_1LB1LF_1LB0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA1RD_1RA---_1RB1RF_1RB0LG_0LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13337_01 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0LC_0RD1LA_0RF0RG_1RB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0RC_0LD1RA_0LF0LG_1LB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13337_02 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0LC_1RA0RE_0RF0LB_1RB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13337_03 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0LC_1RB1LA_0RF0RG_1RB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0RC_1LB1RA_0LF0LG_1LB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13337_04 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_0LB0RC_0RA0RF_1LG0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13337_05 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_1RC0LB_0RA0RF_1RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13337_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1RD_0RA1LD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13337_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LD_1LE1RG_0RF0RA_0RD0LC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13337_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD1LD_1RC0LB_0RA0RF_1RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13337_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RF0LD_1LE1RD_0RF0RA_1RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13337_10 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RF0LD_1LE1RD_0RF0RA_1RB1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13337_11 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_0RE1LF_1RA0LG_0LE1LA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_---0RD_0LE1RF_1LA0RG_0RE1RA_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13337_12 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_0RE1LG_1RA0LF_0LD1LA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_---0RD_0LE1RG_1LA0RF_0RD1RA_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13337_13 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_1LE1RG_1RA1RF_0RA0LF_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13337_14 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0RD_1RE1LE_0LF1RB_0RG1LG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
