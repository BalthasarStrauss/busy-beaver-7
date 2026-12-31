(* SBC7_19495.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19495) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19495_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_0LE0LG_0RF0LD_1LA1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_0RE0RG_0LF0RD_1RA1LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F A C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19495_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_0LE1LG_0RF0LD_1LA1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_0RE1RG_0LF0RD_1RA1LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19495_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LB_1LA1LG_0RF1RE_1RC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RB_1RA1RG_0LF1LE_1LC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19495_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LG_1LA0LB_1RF1LE_0RC0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RG_1RA0RB_1LF1RE_0LC0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19495_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LG_1LA1LF_0RF1RE_0LA1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RG_1RA1RF_0LF1LE_0RA1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19495_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LG_1LA1LF_0RF1RE_0LA1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RG_1RA1RF_0LF1LE_0RA1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19495_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LG_1LB0LA_1RG0RF_0RG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RG_1RB0RA_1LG0LF_0LG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A D [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19495_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0RB_1RE0LE_0RF0RG_1LC1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19495_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0RB_1RE0LE_0RF1RG_1LC1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19495_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0RE_0LE1RF_0RF1LG_1LE1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0LE_0RE1LF_0LF1RG_1RE1LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G C [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19495_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0RE_1LA0LG_1RF1RC_1LF1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0LE_1RA0RG_1LF1LC_1RF1RB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19495_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0RG_1RA0LE_1RG1RF_1LD---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19495_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1LG_1LA1RF_1RD1LC_0RC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19495_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA0LE_0RG0RF_0LC---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19495_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA0LE_0RG0RF_1LG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
