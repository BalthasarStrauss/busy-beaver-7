(* SBC7_15000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15000_00 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA0LG_1LE0RE_1LA0RC_1LD0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA0RG_1RE0LE_1RA0LC_1RD0RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15000_01 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA0RC_1LE1LB_1LA1RF_---0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA0LC_1RE1RB_1RA1LF_---0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15000_02 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA0RG_1LE0RF_1LA1LG_0LA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15000_03 : ~halts (TM_from_str "1RB0RF_0RC0RD_1RD---_1LE1RG_1LA0RF_0RD0LD_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15000_04 : ~halts (TM_from_str "1RB0RF_0RC0RE_0LD1LA_1LE1LD_1RA1LC_0RG0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LE_0RD1RA_1RE1RD_1LA1RC_0LG0RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D A [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15000_05 : ~halts (TM_from_str "1RB0RF_0RC0RE_0RD1RG_1LA0RF_1LD1RC_0RE0LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15000_06 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0RG_1LE0LC_1RA0LC_0LE1LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15000_07 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1RF_0LE0LG_0RF1LC_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1LF_0RE0RG_0LF1RC_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15000_08 : ~halts (TM_from_str "1RB0RF_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1RB1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15000_09 : ~halts (TM_from_str "1RB0RF_0RC0RF_1RD0LE_0LC1RF_1LC1RE_1RB1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15000_10 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1LG_1LE0LB_1RA0LC_0RA0LF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15000_11 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1LG_1RE0LB_1LF1RA_0LC0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15000_12 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1RA_1RE0LB_1LF1LB_0LC0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15000_13 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1RA_1RE0LB_1LF1RA_0LC0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15000_14 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1RA_1RE0LB_1LF1RF_0LC0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
