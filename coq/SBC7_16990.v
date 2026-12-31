(* SBC7_16990.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16990) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16990_00 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA1RG_0LF0RA_1LG1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA1LG_0RF0LA_1RG1RC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16990_01 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LF_0LA0RB_1LD0RF_0RG---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16990_02 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LF_0LA0RB_1LD0RG_0RF1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16990_03 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LF_0LA0RD_0LF---_0RD1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RF_0RA0LD_0RF---_0LD1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16990_04 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LF_0LA0RD_0LF---_0RD1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RF_0RA0LD_0RF---_0LD1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16990_05 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LF_0LA0RD_0LF---_0RD1LG_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RF_0RA0LD_0RF---_0LD1RG_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16990_06 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LG_0LA0RB_0LF0RA_0LA1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RG_0RA0LB_0RF0LA_0RA1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16990_07 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LG_0LA0RB_0LF0RG_0LA1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RG_0RA0LB_0RF0LG_0RA1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16990_08 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1RA_0LA---_0LF0RF_0RG0LG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16990_09 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1RA_0LA---_0LF0RG_0LG0LF_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16990_10 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1RA_0LA0LB_1LF0RG_0RD0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16990_11 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1RA_0LA0LF_0LD0RG_0RC1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16990_12 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1RA_0LA0LF_0LD0RG_0RC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16990_13 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1RA_0LA0RB_0LF0RG_0RC1LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16990_14 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1RA_0LA0RB_0LF0RG_0RC1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
