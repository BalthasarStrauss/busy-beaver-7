(* SBC7_17767.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17767) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17767_00 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LA1RB_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RA1LB_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17767_01 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LE1RB_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RE1LB_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17767_02 : ~halts (TM_from_str "1RB0LC_0LC1LF_0RD1LB_1RE0LC_1LC1RC_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RF_0LD1RB_1LE0RC_1RC1LC_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17767_03 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RE_1RC1LF_1LC0LA_0LA1LG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LE_1LC1RF_1RC0RA_0RA1RG_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17767_04 : ~halts (TM_from_str "1RB0LC_0RC0LD_1RD---_0RE1LG_0LF1RB_1LD1LA_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_1LD---_0LE1RG_0RF1LB_1RD1RA_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17767_05 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1LF_1RE1LA_1LA0RF_1RE1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1RF_1LE1RA_1RA0LF_1LE1RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17767_06 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD1RE_0RC---_1LF1LG_1LA0LG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD1LE_0LC---_1RF1RG_1RA0RG_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17767_07 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA1RF_1LC0RD_0LG1LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_0RD1RF_1RA1LF_1RC0LD_0RG1RE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17767_08 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LF_1LA1LD_1LC1RB_0LG---_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RF_1RA1RD_1RC1LB_0RG---_0LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17767_09 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB0RD_1LE0RE_0LF0RE_1LA---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RB0LD_1RE0LE_0RF0LE_1RA---_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_17767_10 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0RA_1LE0RG_1LF0LE_0LA1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LF_1LD0LA_1RE0LG_1RF0RE_0RA1LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17767_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LE1LE_1RF0RA_1RG0RE_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1RE1RE_1LF0LA_1LG0LE_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [0] [1] [0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17767_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RA_0LA1RE_0RF0RA_1RB0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0LA_0RA1LE_0LF0LA_1LB0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17767_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_1LE1RE_0RF0LG_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_1RE1LE_0LF0RG_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17767_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1RD1LF_1RE0RA_1LC1RB_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1LD1RF_1LE0LA_1RC1LB_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
