(* SBC7_17746.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17746) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17746_00 : ~halts (TM_from_str "1RB---_0RC0LA_1RD1LG_0RE0LF_1LF1RE_0LC0LB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1LD1RG_0LE0RF_1RF1LE_0RC0RB_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17746_01 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RE_0LE0RA_1LG1LF_1LB0LA_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LE_0RE0LA_1RG1RF_1RB0RA_0LF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17746_02 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0LA_1RC1LF_1LB0LA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0RA_1LC1RF_1RB0RA_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17746_03 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0LA_1RC1LF_1LB0LA_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0RA_1LC1RF_1RB0RA_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17746_04 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0LA_1RC1LF_1LB0LA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0RA_1LC1RF_1RB0RA_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17746_05 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE1LE_0LA1LF_1LB0RD_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE1RE_0RA1RF_1RB0LD_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17746_06 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE1LF_0LA1RC_1LB0LA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE1RF_0RA1LC_1RB0RA_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17746_07 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE1LF_0LA1RC_1LB0LA_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE1RF_0RA1LC_1RB0RA_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17746_08 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE1RB_0LA1LF_1LB0LA_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE1LB_0RA1RF_1RB0RA_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17746_09 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE1RD_0LA1LF_1LB0LA_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE1LD_0RA1RF_1RB0RA_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17746_10 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RE_1LE1LF_0RG1RB_0LB0LA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0RD0LE_1RE1RF_0LG1LB_0RB0RA_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17746_11 : ~halts (TM_from_str "1RB---_0RC0LD_0LD1RG_0LE0LD_0LA1LF_1LB0LA_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0RD1LG_0RE0RD_0RA1RF_1RB0RA_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17746_12 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0LE_1LE1LF_0LB1LB_1RG0LA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0RE_1RE1RF_0RB1RB_1LG0RA_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17746_13 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1LC_1LE0LG_1LE1LF_1LA1LB_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD1RC_1RE0RG_1RE1RF_1RA1RB_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17746_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LF_0LE0RA_1LG1LF_1RE0LB_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RF_0RE0LA_1RG1RF_1LE0RB_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
