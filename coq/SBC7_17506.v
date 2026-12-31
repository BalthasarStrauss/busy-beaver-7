(* SBC7_17506.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17506) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17506_00 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RE_0LE0LB_0LG0RF_0RD---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LE_0RE0RB_0RG0LF_0LD---_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17506_01 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0LA_1LE1LG_1LE1LF_1LA1LB_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0RA_1RE1RG_1RE1RF_1RA1RB_0LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_17506_02 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RG_1LE0LA_1LF0LD_1LB1LG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LG_1RE0RA_1RF0RD_1RB1RG_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17506_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_0RG1LF_0LB1LC_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_0LG1RF_0RB1RC_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17506_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RF_1RA1LC_0RC0LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LF_1LA1RC_0LC0RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17506_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RG_0LG0LF_0RE1LE_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LG_0RG0RF_0LE1RE_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17506_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RG_0LG0LF_1RA1LE_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LG_0RG0RF_1LA1RE_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17506_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RA_0LE0RF_0LG0LF_0RE1LE_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LA_0RE0LF_0RG0RF_0LE1RE_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17506_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RB_0RA1LF_0LB0LA_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LB_0LA1RF_0RB0RA_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17506_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RG_0RA1LF_0LB1LA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LG_0LA1RF_0RB1RA_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17506_10 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_1LB0LB_1LB1LC_0RG1LG_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_1RB0RB_1RB1RC_0LG1RG_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17506_11 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_1LB0LB_1LB1LC_0RG1LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_1RB0RB_1RB1RC_0LG1RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17506_12 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_1LE0RA_0RG0LF_1LB1LC_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RC_1RE0LA_0LG0RF_1RB1RC_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17506_13 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE0LD_1LB1LC_0LA0RG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE0RD_1RB1RC_0RA0LG_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17506_14 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE0LG_1LB1LC_0LA0RG_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE0RG_1RB1RC_0RA0LG_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
