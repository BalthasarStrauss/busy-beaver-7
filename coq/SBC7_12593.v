(* SBC7_12593.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12593) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12593_00 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1RF_0LA1RE_0RF---_0LG0RF_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1LF_0RA1LE_0LF---_0RG0LF_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12593_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RF0LE_1RA0LE_0RG0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12593_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1LE---_1RF0RF_0LB1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_12593_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LG_1RE1LE_0LF0RA_0LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RG_1LE1RE_0RF0LA_0RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12593_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0RB0LG_1RF1RA_1LE0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12593_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RG_0LB0RE_1RF---_1RG0RC_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12593_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_0RF0RA_0LA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_0LF0LA_0RA0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12593_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LG_0LF1RE_1LE0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LC0RG_0RF1LE_1RE0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12593_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RA_1RE0RG_0LE1LA_1RD---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LA_1LE0LG_0RE1RA_1LD---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12593_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0RE_1LE0LB_1LB1LG_0LA1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0LE_1RE0RB_1RB1RG_0RA1LC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12593_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0RA1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0LA1RF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12593_11 : ~halts (TM_from_str "1RB0LC_1LA1LD_1RA1LE_0LC0RD_0LF0LG_1RB0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1LA1RE_0RC0LD_0RF0RG_1LB0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12593_12 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LF_1RB0LE_0LC0RE_0LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD1RF_1LB0RE_0RC0LE_0RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12593_13 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LF_1RB0LG_0LC0RE_0LD0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD1RF_1LB0RG_0RC0LE_0RD0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12593_14 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD0LE_1RE1LB_0RF---_1LG0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0RD0RE_1LE1RB_0LF---_1RG0LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
