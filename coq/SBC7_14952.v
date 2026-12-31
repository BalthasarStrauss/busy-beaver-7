(* SBC7_14952.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14952) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_14952_00 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LE_1RF1RE_0LF1LC_1RA1RF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [1] [0;1;0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14952_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1LE0LD_0LA0LF_1LC0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LA_1RE0RD_0RA0RF_1RC0RE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14952_02 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1RE0LD_0LF0RA_0LC0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14952_03 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LA_1RB1LE_0LF0LD_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RA_1LB1RE_0RF0RD_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14952_04 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LA_1RB1LE_1LF0LD_0LC---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RA_1LB1RE_1RF0RD_0RC---_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14952_05 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1LC_0LC0RE_0RA1LF_0LG---_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_14952_06 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1LC_0LC1RE_0RA1LF_---0LG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14952_07 : ~halts (TM_from_str "1RB0RE_1RC1LB_1LB1RD_0RE0RC_0RF0RG_1LG---_0LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14952_08 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RB_0RF0RA_1LC1LB_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LB_0LF0LA_1RC1RB_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14952_09 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB---_1RA0LE_1RD1LF_0LG0RA_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14952_10 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1LA_1RE0LD_1RC1RF_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14952_11 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LD---_0LB1RE_0RF0LG_1LD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14952_12 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LD0RD_0LE1LC_1RE1RF_0RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14952_13 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LD1RF_0LB1RE_0RC1LB_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14952_14 : ~halts (TM_from_str "1RB0RE_1RC1LD_0RD0LA_1LE0LG_0RF0LF_0LB1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RD_0LD0RA_1RE0RG_0LF0RF_0RB1RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
