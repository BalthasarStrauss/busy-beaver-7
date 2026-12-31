(* SBC7_14447.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14447) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14447_00 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD---_1RB1LE_0RG1LF_1LA0RA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD---_1LB1RE_0LG1RF_1RA0LA_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14447_01 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1LA_1LA1LE_0RG0LF_0RG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1RA_1RA1RE_0LG0RF_0LG---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14447_02 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1LA_1LA1LE_0RG0LF_1LD---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1RA_1RA1RE_0LG0RF_1RD---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14447_03 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1RF_0RA0LE_1LA1LF_0LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1LF_0LA0RE_1RA1RF_0RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14447_04 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1RG_0LG0LE_1LD1LF_0RA---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_14447_05 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD0LD_0RE0LG_1LF0RA_0LC---_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [0] [0] [0;1] [0] [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14447_06 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD0LF_1LE0LA_1LB0RB_0RC0LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D D [1] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14447_07 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD0RF_0RE0LD_1LF1RA_0LG---_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14447_08 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LC0RD_1RB1LE_0LD0LF_0RA0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14447_09 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LC0RD_1RB1LE_0LD0LF_0RD0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14447_10 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_1LA1LD_0RA0RF_0LA0RD_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_1RA1RD_0LA0LF_0RA0LD_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14447_11 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LF_1RB1LB_0RF1LF_0LB1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0RF_1LB1RB_0LF1RF_0RB1RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14447_12 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RD_0LA0LE_1RA1LF_0LB0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LD_0RA0RE_1LA1RF_0RB0RD_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14447_13 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1LF_1RB1LE_0RA0LD_1LA0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1RF_1LB1RE_0LA0RD_1RA0LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14447_14 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD---_0LE0RF_1LE1RF_1LA0RG_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
