(* SBC7_19662.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19662) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19662_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF0LB_0RC0LD_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF0RB_0LC0RD_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19662_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA1LD_0RD0LD_0RG0RD_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19662_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RA0RE_0LF0RB_1RG0LG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19662_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_1LF1RF_0LA0LD_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_1RF1LF_0RA0RD_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19662_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_1LF1RF_0LA0LD_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_1RF1LF_0RA0RD_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19662_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA1LB_0LF0RC_0RC0LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA1RB_0RF0LC_0LC0RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19662_06 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LD_0LA0RD_1LF0RA_1LG1LD_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RD_0RA0LD_1RF0LA_1RG1RD_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19662_07 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LD_0LA0RD_1LF1LC_1LG1LD_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RD_0RA0LD_1RF1RC_1RG1RD_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19662_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LD_0LA0RD_1LF1LF_1LG1LD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RD_0RA0LD_1RF1RF_1RG1RD_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19662_09 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LD_0LA0RD_1LF1LF_1LG1LD_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RD_0RA0LD_1RF1RF_1RG1RD_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19662_10 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LD_0LA0RD_1RA1LF_1LG1LD_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RD_0RA0LD_1LA1RF_1RG1RD_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_19662_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LD_1LE1RE_0RG0LF_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19662_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LG_0LA0RD_1LF0RA_1LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RG_0RA0LD_1RF0LA_1RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19662_13 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LG_0LA0RD_1LF1LF_1LC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RG_0RA0LD_1RF1RF_1RC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19662_14 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LG_0LA0RD_1RA1LF_1LC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RG_0RA0LD_1LA1RF_1RC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
