(* SBC7_19671.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19671) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19671_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD---_1LE0RF_1LF0RF_0LG1RB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD---_1RE0LF_1RF0LF_0RG1LB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19671_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD---_1LE0RF_1LF1LC_0LG1RB_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD---_1RE0LF_1RF1RC_0RG1LB_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19671_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD---_1LE0RF_1LF1LC_0LG1RB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD---_1RE0LF_1RF1RC_0RG1LB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19671_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD0LA_1LE0LA_1LE1LF_0LG1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD0RA_1RE0RA_1RE1RF_0RG1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19671_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD0LA_1LE0LA_1LE1LF_0LG1LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD0RA_1RE0RA_1RE1RF_0RG1RB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19671_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD0LA_1LE0LA_1LE1LF_1LG1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD0RA_1RE0RA_1RE1RF_1RG1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19671_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD1LC_1LE0LA_1LE1LF_0LG1LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD1RC_1RE0RA_1RE1RF_0RG1RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19671_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD1LC_1LE0LA_1LE1LF_1LG1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD1RC_1RE0RA_1RE1RF_1RG1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19671_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA0RG_---0RE_1LF0LB_0LA0LF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RA0LG_---0LE_1RF0RB_0RA0RF_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19671_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA0RG_---0RE_1LF0LB_0LA0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RA0LG_---0LE_1RF0RB_0RA0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19671_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA1RF_0LA0RE_1LB1LD_0RG1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RA1LF_0RA0LE_1RB1RD_0LG1LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19671_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA1RF_1RC0LA_0LA1LB_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19671_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LB0LD_0LA---_0RF0LG_1RG1LF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RB0RD_0RA---_0LF0RG_1LG1RF_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D G [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19671_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB1LD_0RG---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB1RD_0LG---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19671_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RC_0LB0LG_1RC0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LC_0RB0RG_1LC0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
