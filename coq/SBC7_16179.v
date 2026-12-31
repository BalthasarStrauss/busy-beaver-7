(* SBC7_16179.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16179) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16179_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA0RB_0LA1RB_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16179_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA0RB_0LF1LB_0RD0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16179_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA0RB_0LF1RB_0RD1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16179_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA0RB_0RF1LB_0RD0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16179_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0RA0RE_0LF0RB_1RB0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16179_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RG_0LA---_0LF0RG_0RC0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LG_0RA---_0RF0LG_0LC0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16179_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RG_0LA---_0LF1LB_0RC0LD_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LG_0RA---_0RF1RB_0LC0RD_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16179_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RG_0LA---_0LF1LF_0RC0LD_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LG_0RA---_0RF1RF_0LC0RD_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16179_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RG_0LA0LD_1LF---_1LC1RD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LG_0RA0RD_1RF---_1RC1LD_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_16179_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LD_1LE---_1LF0LD_0LG0LC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0RD_1RE---_1RF0RD_0RG0RC_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16179_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LE_0LE1RA_1LF0RD_1LC0RC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [1] [1] [1;0;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_16179_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RF_0LE0LA_1LB1LD_1RB---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LF_0RE0RA_1RB1RD_1LB---_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16179_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1LD_0RE1LB_1LF0LB_0LA0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD1RD_0LE1RB_1RF0RB_0RA0RF_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16179_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1RA_1RE0LA_0LA1LF_0RF0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16179_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1RA_1RE0LG_0LA1RF_---1LD_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
