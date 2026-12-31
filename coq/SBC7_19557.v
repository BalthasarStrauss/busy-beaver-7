(* SBC7_19557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_19557_00 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LF_1LE0RG_1LC1LF_0LA1RB_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RF_1RE0LG_1RC1RF_0RA1LB_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_19557_01 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LF_1LE0RG_1LC1LF_0LA1RB_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RF_1RE0LG_1RC1RF_0RA1LB_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D F [0] [1] [0;1] [1] [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19557_02 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LG_0LA0LE_0LA1RB_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RG_0RA0RE_0RA1LB_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19557_03 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LG_0LA0LE_0LA1RB_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RG_0RA0RE_0RA1LB_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19557_04 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LG_0LA0LF_0LA1RB_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RG_0RA0RF_0RA1LB_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19557_05 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LG_0LA0LF_0LA1RB_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RG_0RA0RF_0RA1LB_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19557_06 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RE_0LA0LD_0RF0LC_1RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19557_07 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RE_0LA0LD_0RF0LG_1RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19557_08 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RE_0LA0LD_1LC0RF_1RG0RB_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19557_09 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1LC_0LE0LG_0LA1LF_1LA---_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1RC_0RE0RG_0RA1RF_1RA---_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19557_10 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RB_0LE0LG_0LA1LF_1LA---_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LB_0RE0RG_0RA1RF_1RA---_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19557_11 : ~halts (TM_from_str "1RB1LD_0RC0LB_0RD0LE_1LE0RG_0LF---_0LA1LA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0LD0RE_1RE0LG_0RF---_0RA1RA_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [0] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010111 d1=011011 d1a=011 *)
Lemma sbc7_19557_12 : ~halts (TM_from_str "1RB1LD_0RC0LB_0RD1RA_1LE0RG_1LF1RF_0LA0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0LD1LA_1RE0LG_1RF1LF_0RA0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_19557_13 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD0RE_1LA1LF_1RA0RG_0LG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_1RD0LE_1RA1RF_1LA0LG_0RG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19557_14 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_0LC0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
