(* SBC7_14114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14114_00 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RF1LD_1LE0LG_0LC1RA_0RD0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LF1RD_1RE0RG_0RC1LA_0LD0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14114_01 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1RD_1RE0RG_1LA1LB_1RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_---1LD_1LE0LG_1RA1RB_1LA0RG_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14114_02 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA0RD_1RE0LC_1LA1RG_1LD---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RA0LD_1LE0RC_1RA1LG_1RD---_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14114_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA0RD_1RE1LB_1LA0RD_1LG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RA0LD_1LE1RB_1RA0LD_1RG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14114_04 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA0RD_1RE1LB_1LA0RD_1LG---_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RA0LD_1LE1RB_1RA0LD_1RG---_1LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14114_05 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1LA_0RE---_1LC0RC_0LG0RE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RA1RA_0LE---_1RC0LC_0RG0LE_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14114_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1LA_0RE---_1LC0RC_0LG0RE_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RA1RA_0LE---_1RC0LC_0RG0LE_0LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14114_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1LA_0RE---_1LC1RB_0LG0RE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RA1RA_0LE---_1RC1LB_0RG0LE_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14114_08 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1LA_0RE---_1LC1RB_0LG0RE_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0RA1RA_0LE---_1RC1LB_0RG0LE_0LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14114_09 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE---_1LC1RA_0RE0LG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14114_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE---_1LC1RA_0RE0LG_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14114_11 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE---_1LC1RA_0RE0LG_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14114_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE---_1LC1RA_0RE0LG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14114_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE0RG_1LC1RA_0RE0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14114_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1RD_0RE0RG_1LC1RA_0RE0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
