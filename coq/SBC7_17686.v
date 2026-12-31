(* SBC7_17686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17686_00 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE1LE_0LA1LF_1LB0RD_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE1RE_0RA1RF_1RB0LD_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17686_01 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE1LF_0LA1RC_1LB0LA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE1RF_0RA1LC_1RB0RA_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_17686_02 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1LG_0LE0LE_1LA0RF_0RB0LD_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1RG_0RE0RE_1RA0LF_0LB0RD_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E C [0] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17686_03 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0LA_1LE0LG_1LF0LF_1LB1LC_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0RA_1RE0RG_1RF0RF_1RB1RC_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17686_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1LC_0LG1RE_0RF0LB_1LD0RC_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RA1RC_0RG1LE_0LF0RB_1RD0LC_0LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17686_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LG_0LE0RA_1LG1LF_0LB1LA_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RG_0RE0LA_1RG1RF_0RB1RA_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17686_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE0RG_1RA1LF_0LB1LA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE0LG_1LA1RF_0RB1RA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17686_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_0RA1LF_0LB0LA_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_0LA1RF_0RB0RA_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17686_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE1RG_0RB1LF_0LB1RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE1LG_0LB1RF_0RB1LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17686_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE1RG_1RA1LF_0LB1RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE1LG_1LA1RF_0RB1LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17686_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE1RB_1RA1LF_0LB1RC_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE1LB_1LA1RF_0RB1LC_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17686_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RB_0RA1LF_0LB0LA_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LB_0LA1RF_0RB0RA_1RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17686_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RB_0RA1LF_0LB1LA_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LB_0LA1RF_0RB1RA_0RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17686_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RB_0RA1LF_0LB1LA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LB_0LA1RF_0RB1RA_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17686_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RB_0RA1LF_0LB1LA_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LB_0LA1RF_0RB1RA_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
