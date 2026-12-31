(* SBC7_19702.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19702) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA1RG_1LF0RD_0LB---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA1LG_1RF0LD_0RB---_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA1RG_1LF0RD_0LB0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA1LG_1RF0LD_0RB0LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA1RG_1LF0RD_0LB0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA1LG_1RF0LD_0RB0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19702_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA0RD_0LB0LG_0LA1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA0LD_0RB0RG_0RA1LB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19702_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA1RG_1LD1LB_0LA0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA1LG_1RD1RB_0RA0LD_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19702_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RF_0RE0RD_0LB1LF_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LF_0LE0LD_0RB1RF_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RG_0LA0RD_1LF0RD_0LB---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LG_0RA0LD_1RF0LD_0RB---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RG_0LA0RD_1LF0RG_0LB---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LG_0RA0LD_1RF0LG_0RB---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RG_0LA0RD_1LF1LB_0LB---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LG_0RA0LD_1RF1RB_0RB---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RG_0LA1RB_1LF0RD_0LB---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LG_0RA1LB_1RF0LD_0RB---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RG_0LA1RB_1LF0RD_0LB---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LG_0RA1LB_1RF0LD_0RB---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RG_0LA1RB_1LF0RG_0LB---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LG_0RA1LB_1RF0LG_0RB---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RG_0LA1RB_1LF0RG_0LB---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LG_0RA1LB_1RF0LG_0RB---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RG_0LA1RB_1LF1LB_0LB---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LG_0RA1LB_1RF1RB_0RB---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19702_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RG_0LA1RB_1LF1LB_0LB---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LG_0RA1LB_1RF1RB_0RB---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
