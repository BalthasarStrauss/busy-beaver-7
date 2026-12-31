(* SBC7_16350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_16350_00 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1LA_0RE---_1RA0LG_1RE1RB_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1RA_0LE---_1LA0RG_1LE1LB_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16350_01 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC1LB_0LA0RB_1LG---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC1RB_0RA0LB_1RG---_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16350_02 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC1LB_0LA0RB_1LG---_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC1RB_0RA0LB_1RG---_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16350_03 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC1LG_0LA0RB_1LB---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC1RG_0RA0LB_1RB---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16350_04 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC1LG_0LA0RB_1LB---_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC1RG_0RA0LB_1RB---_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16350_05 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LF0RD_1RE---_1LA0RG_0RG1RE_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16350_06 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RB1LA_0RE0LG_1LB1RB_1RD0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1LB1RA_0LE0RG_1RB1LB_1LD0RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16350_07 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RB1LA_1RE---_1LA0RG_0RG1RE_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16350_08 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RB1LA_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16350_09 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RB1LA_1RE---_1LA0RG_0RG1RE_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16350_10 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RB1LC_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16350_11 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RC1LB_1LE1RD_1LA1RB_0LA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1LC1RB_1RE1LD_1RA1LB_0RA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16350_12 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RD0RB_1RE1RG_1LA0LE_1LA0LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16350_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RD1RD_0RE---_1LF1RG_0LA1LD_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16350_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RF1RD_0RE---_1LF1RA_0LA0LG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
