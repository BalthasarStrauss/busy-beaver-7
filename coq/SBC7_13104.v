(* SBC7_13104.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13104) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13104_00 : ~halts (TM_from_str "1RB0LA_0RC0LE_0LD1RF_1LE0LA_1RC0LA_0RG---_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13104_01 : ~halts (TM_from_str "1RB0LA_0RC0LG_1RD---_0RE1RE_0LF0RE_1LG0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1LD---_0LE1LE_0RF0LE_1RG0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13104_02 : ~halts (TM_from_str "1RB0LA_0RC0RA_0RD0LE_0LE0RG_1LF1LB_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13104_03 : ~halts (TM_from_str "1RB0LA_0RC0RA_0RD0LE_1LB0RG_1LF0RC_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13104_04 : ~halts (TM_from_str "1RB0LA_0RC0RA_0RD0LF_1LE1RB_1LB0RB_1LG---_1LC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D B [1] [0] [1;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13104_05 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD1LF_0RE0RF_1LB1RC_0LC0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_13104_06 : ~halts (TM_from_str "1RB0LA_0RC0RD_1RD0LE_1LE0RA_1LG0LF_1LC---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1LD0RE_1RE0LA_1RG0RF_1RC---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E G [0] [1] [1;0] [1] [0;1;0;1;0;1] [0;1;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13104_07 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_0LE0RA_1RF0LB_1LD0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13104_08 : ~halts (TM_from_str "1RB0LA_0RC1LA_1LD0RF_0LE0LG_1RB1LC_0LE1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RA_1RD0LF_0RE0RG_1LB1RC_0RE1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13104_09 : ~halts (TM_from_str "1RB0LA_0RC1LD_0LD1RF_1RE0LA_0LB0RA_0RG---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13104_10 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD1RE_0LE0RA_1RF0LB_0RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13104_11 : ~halts (TM_from_str "1RB0LA_0RC1LE_0LD1RF_1LE1LA_1RC1RD_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13104_12 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RC_1LA1RE_0RF---_0LG0RB_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13104_13 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RE_0RF---_0LG0RB_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13104_14 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RG_0RF---_0LC0RB_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
