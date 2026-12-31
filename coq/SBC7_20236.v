(* SBC7_20236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20236_00 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA1LD_0LE1LF_1RF0LC_0RB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA1RD_0RE1RF_1LF0RC_0LB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20236_01 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA1LD_0LE1LF_1RF0LC_0RB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA1RD_0RE1RF_1LF0RC_0LB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20236_02 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA1LD_0LE1LF_1RF0LC_0RB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA1RD_0RE1RF_1LF0RC_0LB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20236_03 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA1LD_0LE1LG_1RF0LC_0RB---_0RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA1RD_0RE1RG_1LF0RC_0LB---_0LG1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_20236_04 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LD0LC_0RA1LG_1RF---_0LB1RG_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [0] [0] [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20236_05 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RF0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20236_06 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LG0LD_1RE1LF_1RB0RE_0RF0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20236_07 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RA1RB_1RE---_1LF0RF_0RB0LG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20236_08 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RC0LD_0RE1RF_0LB0RA_0RG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20236_09 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RC0LD_0RE1RF_0LB0RA_0RG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20236_10 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RD0LC_0RE1LA_0LB1RF_0RG---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20236_11 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE0LD_0RE0RG_0LB0RF_1RA0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20236_12 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RF0LD_0RE0LF_0LB0RA_0RC0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20236_13 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RF0LD_0RE1RF_0LB0RA_0RC0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20236_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RF0LD_0RE1RG_0LB0RA_1RA0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
