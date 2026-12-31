(* SBC7_19855.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19855) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19855_00 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA0RG_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA0LG_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19855_01 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RG_0RB---_0RF0LG_1LG1LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LG_0LB---_0LF0RG_1RG1RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19855_02 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD1RG_0RB---_1LF0LB_0LA1LB_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19855_03 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LB_1LB1RB_0LA0RC_1LE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0RB_1RB1LB_0RA0LC_1RE1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19855_04 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB1RA_0LA0LG_0LB0LD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19855_05 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD1RA_0RE---_1LF1LB_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19855_06 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD1RA_0RE---_1LF1RA_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19855_07 : ~halts (TM_from_str "1RB1LF_0RC0LF_0RD0RB_1RE1RA_0LA1RG_0LE0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19855_08 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0LA_1RC0RB_0LA0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19855_09 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0LA_1RC0RB_0LA1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19855_10 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0LA_1RC0RB_0LA1RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19855_11 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0LC_1RC0RG_0LA0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19855_12 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0LG_1RC0RB_0LA1RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19855_13 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LB1RD_0RE0RE_1RC0RG_0LA0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19855_14 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RD_0LE0LF_1RB1LC_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LD_0RE0RF_1LB1RC_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
