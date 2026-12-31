(* SBC7_16700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16700_00 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA1LG_0RF0LE_1LB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16700_01 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA1LG_1LA0RF_0LB---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16700_02 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RF0RD_0LE0RF_1LB0RG_0RA1LF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16700_03 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RF1RD_1LB---_0RD0LE_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16700_04 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RF1RD_1LB0RF_0RD0LE_0RA1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16700_05 : ~halts (TM_from_str "1RB1RC_0LC1RF_1LA1LD_1RE0LD_0RB0LA_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16700_06 : ~halts (TM_from_str "1RB1RC_0LC1RF_1LA1LD_1RE0LD_0RB1LA_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16700_07 : ~halts (TM_from_str "1RB1RC_0LC1RF_1RE0LD_0RE1LB_1LB0RG_0RE0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=11100 d1=11110 d1a=- *)
Lemma sbc7_16700_08 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RE0LD_1RA1LC_0RA1RF_1LG---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1;0;0] [0] [1;1;1;0;0] [1;1;1;1;0] [0;1;1;0;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_16700_09 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RE0LD_1RC1LF_0RF---_1LB0RA_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LG_1LE0RD_1LC1RF_0LF---_1RB0LA_0RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F B [0] [1] [0;1;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16700_10 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RE1LD_0LB0LG_0RF0LC_0RA0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16700_11 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF0LD_0RE0LG_1LB---_0RA0RF_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16700_12 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF0LD_0RE0LG_1LB---_0RA0RF_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16700_13 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF0RD_0LE0RF_1LB---_0RA1LF_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16700_14 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF0RD_0LE0RF_1LB---_0RA1LF_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
