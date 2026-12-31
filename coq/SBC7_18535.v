(* SBC7_18535.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18535) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18535_00 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RA_1RF0LB_0RD---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18535_01 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RF_1RF0LB_0RD---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18535_02 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RF_1RF0LB_0RD---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18535_03 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RF_1RF0LB_0RD---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_18535_04 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD1RF_1RE0RA_1RF0LG_0LE---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [1;0;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18535_05 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RF_0LA0LA_1LB0RG_1RE---_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18535_06 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RF_0LA0LG_1LB0RG_1RE---_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18535_07 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RE_0LA0RB_1RF1LD_0RG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18535_08 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RF_0LA0RB_0RC1LD_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18535_09 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RF_0LA0RB_0RC1LD_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18535_10 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RF_0LA0RB_0RC1LD_0RD1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18535_11 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RF_0LA0RB_0RC1LD_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18535_12 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RF_0LA0RB_0RC1LD_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18535_13 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RF_0LA0RB_0RC1LG_0RD1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18535_14 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1LD_1LD---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
