(* SBC7_17566.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17566) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17566_00 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1LD_1RE0LF_1RB0RD_0LE0LC_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RF1RD_1LE0RF_1LB0LD_0RE0RC_1RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C F [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17566_01 : ~halts (TM_from_str "1RB---_0RC0LA_0RD0RB_1LD1LE_0LF0LB_0LG0LD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_0LD0LB_1RD1RE_0RF0RB_0RG0RD_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17566_02 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE---_0LA1LF_1LB0LA_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE---_0RA1RF_1RB0RA_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17566_03 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0RA_0LA1LF_1LB0LA_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0LA_0RA1RF_1RB0RA_1LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17566_04 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_1RC0LE_0LA1LF_1LB0LA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_1LC0RE_0RA1RF_1RB0RA_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17566_05 : ~halts (TM_from_str "1RB---_0RC0LC_1LB1LD_0LE0RB_1LG0RF_1RE1LF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RB1RD_0RE0LB_1RG0LF_1LE1RF_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17566_06 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0LG_1LE0LG_1LE1LF_1LA1LB_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0RG_1RE0RG_1RE1RF_1RA1RB_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17566_07 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RE_1LE0LA_1LF1LG_0RE1RB_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LE_1RE0RA_1RF1RG_0LE1LB_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17566_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_0RA1LF_0LB0RG_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_0LA1RF_0RB0LG_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17566_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_0RA1LF_0LB1LA_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_0LA1RF_0RB1RA_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17566_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_1RA1LF_0LB0LA_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_1LA1RF_0RB0RA_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17566_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE1RE_1LG1LF_0LB1RB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE1LE_1RG1RF_0RB1LB_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17566_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE1RG_0RA1LF_0LB1RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE1LG_0LA1RF_0RB1LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17566_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0RF1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0LF1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17566_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RC_0LE0RG_1RA1LF_0LB0LA_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LC_0RE0LG_1LA1RF_0RB0RA_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
