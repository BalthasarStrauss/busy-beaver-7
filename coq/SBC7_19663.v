(* SBC7_19663.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19663) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RD_0LA0LG_1LF1LB_0LA0LD_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LD_0RA0RG_1RF1RB_0RA0RD_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RD_0LA0LG_1LF1LB_0LA0LD_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LD_0RA0RG_1RF1RB_0RA0RD_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_02 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RD_0LA0LG_1LF1LB_0LA0LF_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LD_0RA0RG_1RF1RB_0RA0RF_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_03 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RD_0LA1LG_1LF1LB_1LC0LD_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LD_0RA1RG_1RF1RB_1RC0RD_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_19663_04 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RE_1LC0RA_0LF1RF_0LG0RE_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_05 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_0LA0LF_1LD1LG_0LA0RG_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_0RA0RF_1RD1RG_0RA0LG_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_06 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_0LA0LF_1LD1LG_0LA1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_0RA0RF_1RD1RG_0RA1RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_07 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_0LA0LF_1LD1LG_0LA1LF_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_0RA0RF_1RD1RG_0RA1RF_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19663_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_0LE0RE_1LG1LB_1LC0RG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_0RE0LE_1RG1RB_1RC0LG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_09 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0LA0LE_1LF1LG_0LA0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0RA0RE_1RF1RG_0RA0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_10 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0LA0LE_1LF1LG_0LA0LF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0RA0RE_1RF1RG_0RA0RF_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0LA0LE_1LF1LG_0LA0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0RA0RE_1RF1RG_0RA0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0LA0LF_1LD1LB_0LA1LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0RA0RF_1RD1RB_0RA1RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_13 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0LA0LF_1LD1LB_0LA1LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0RA0RF_1RD1RB_0RA1RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19663_14 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0LA0LF_1LD1LB_0LA1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0RA0RF_1RD1RB_0RA1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
