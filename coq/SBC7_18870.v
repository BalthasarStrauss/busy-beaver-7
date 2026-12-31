(* SBC7_18870.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18870) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18870_00 : ~halts (TM_from_str "1RB0RB_1LC0RD_---1RB_1RE1RA_1RF0LG_1LE1RD_1LE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18870_01 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LE0LD_0LE0LG_1RF1LB_0RB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LD_0RE0RD_0RE0RG_1LF1RB_0LB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18870_02 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LF1RD_1LF0RE_1RC0RG_0LA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18870_03 : ~halts (TM_from_str "1RB0RB_1LC0RD_0RG0LD_1RA1LE_0RF0LF_0LG0LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18870_04 : ~halts (TM_from_str "1RB0RB_1LC0RD_0RG0LD_1RA1LE_0RF1LF_1LG0LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18870_05 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LA1LC_0RE1LE_0LF1RA_1LG0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18870_06 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LE1RB_1RC1RF_0LA0LE_0RG0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18870_07 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LE1RB_1RC1RF_0LA0LE_1RG0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18870_08 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LE1RB_1RC1RF_0LA0LE_1RG0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18870_09 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF0LD_0RE1LG_0LC1LF_1RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LD_1RF0RD_0LE1RG_0RC1RF_1LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18870_10 : ~halts (TM_from_str "1RB0RB_1LC0RE_---0LD_1RE0LG_0RF1LA_0LA1RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18870_11 : ~halts (TM_from_str "1RB0RB_1LC0RE_---0LD_1RE0LG_0RF1LA_0LA1RD_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18870_12 : ~halts (TM_from_str "1RB0RB_1LC0RE_---0LD_1RE0LG_0RF1LA_0LG1RD_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18870_13 : ~halts (TM_from_str "1RB0RB_1LC0RE_0RG0LD_0RE1LF_1LF1RC_0LC---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18870_14 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE0LD_1LE---_1RA0LB_0RG1LA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RE0RD_1RE---_1LA0RB_0LG1RA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.
