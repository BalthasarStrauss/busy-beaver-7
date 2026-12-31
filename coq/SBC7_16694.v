(* SBC7_16694.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16694) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16694_00 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA0LD_0LE1LF_1LA---_1LG0RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LF_1RA0RD_0RE1RF_1RA---_1RG0LG_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16694_01 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA0LD_1RE0RD_1LE0LB_1RG---_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_16694_02 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1LD_0LE0LB_0RA1RE_1RG---_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_16694_03 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1LD_0LE0LB_0RA1RE_1RG---_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_16694_04 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1LD_0LE0LB_0RA1RE_1RG---_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16694_05 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1RC_1RF0LE_1LB---_0LG0RA_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16694_06 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1RC_1RF0LE_1LB---_1RG0RA_1LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_16694_07 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LE1LD_0RA0LF_0LD0LB_1RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_16694_08 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LE1LD_0RA1LF_0LD0LB_1RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16694_09 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RD1LC_---0LE_0RB1LA_1RG1RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16694_10 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RG0LD_1LE1LG_1LF0LB_1RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LF_1LG0RD_1RE1RG_1RF0RB_1LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16694_11 : ~halts (TM_from_str "1RB1RC_0LC0RG_0LD1RD_1RE0LF_1LD0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16694_12 : ~halts (TM_from_str "1RB1RC_0LC0RG_0RF0RD_0LE---_1RC0LG_1LD1RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16694_13 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LD1RC_1RF0LE_1LB---_0LG0RA_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16694_14 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE0RD_1LB---_1RF0LC_1RA0RA_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
