(* SBC7_19344.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19344) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19344_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1LC_1RG0LE_1LC1LF_1LD---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD1RC_1LG0RE_1RC1RF_1RD---_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19344_01 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1LF_1RG0LE_1LC0LF_0RE---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD1RF_1LG0RE_1RC0RF_0LE---_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19344_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RG_0RB0LA_1RF0LB_0LD0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19344_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RG_0RB0LA_1RF0LB_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19344_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_0RB0LA_1RF0LB_0LD0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19344_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_0RB0LA_1RF0LB_1LA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19344_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RF_1LA1LA_0LF1LE_0RG0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19344_07 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RG_1LA1LA_0RB1LF_0LG---_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19344_08 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LD0RG_1RA0LE_---1LD_1RG1LB_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19344_09 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0LG_0LF0LE_0LC1LE_0RA0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0RG_0RF0RE_0RC1RE_0LA0LD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19344_10 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RD_1RA0LE_1LD0LE_0RG1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19344_11 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RG_1RA0LE_---1LD_1RG1LB_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_19344_12 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1LG_0RA0LE_1LC1LC_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1RG_0LA0RE_1RC1RC_1RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_19344_13 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1LG_1RB0LE_1LC1LC_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1RG_1LB0RE_1RC1RC_1RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19344_14 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RG_1RE0LG_0LA---_0LG1LE_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
