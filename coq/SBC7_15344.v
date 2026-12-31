(* SBC7_15344.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15344) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15344_00 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RE_0LA0RF_1LF---_0RG0LF_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15344_01 : ~halts (TM_from_str "1RB1LB_0RC0LE_0LD1RF_1LE0RD_1RC0LA_1RG---_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15344_02 : ~halts (TM_from_str "1RB1LB_0RC0LE_0LD1RG_1LE0RG_0LA0RF_---0RD_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15344_03 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LB1RD_1LB1RF_0LA0RG_1LE0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15344_04 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0LG_0LE0LD_0RF1LC_0LA1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0RG_0RE0RD_0LF1RC_0RA1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15344_05 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RF_0LE0LG_0RF1LC_0LA1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LF_0RE0RG_0LF1RC_0RA1LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15344_06 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RF_0LE0LG_1RB1LC_0LA1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LF_0RE0RG_1LB1RC_0RA1LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15344_07 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LB_1LB1RF_0LA0RG_1LE0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15344_08 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LF_1LE0RA_1RG1LF_0LD0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD0RF_1RE0LA_1LG1RF_0RD0RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15344_09 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0RG_1LB0RE_0RF0LA_1LA0RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15344_10 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0RG_1LB0RE_0RF0LA_1LA0RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15344_11 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RD_1LB0RE_0RF0LA_1LA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15344_12 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RD_1LB0RE_0RF0LA_1LA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15344_13 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RD_1LB0RE_0RF0LA_1LA0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15344_14 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RD_1LB1RF_0LA0RG_1LE0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
