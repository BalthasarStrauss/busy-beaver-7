(* SBC7_19718.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19718) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19718_00 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0LA_0LA1RF_0LD0LG_1LD0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19718_01 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0LA_0RE1LB_0LF0LG_1LA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0RA_0LE1RB_0RF0RG_1RA0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19718_02 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0LA_1LA0RC_1LF0LG_0LD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0RA_1RA0LC_1RF0RG_0RD0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19718_03 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0LA_1LA0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0RA_1RA0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19718_04 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0RE_0LA1RF_0LD0LG_1LD0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19718_05 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1LA_0LA1RF_0LD1LG_0RB---_0RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19718_06 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1LA_1LA0RC_1LF0LG_0LD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1RA_1RA0LC_1RF0RG_0RD0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19718_07 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1LA_1LA0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1RA_1RA0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19718_08 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1LC_1LA0LE_1LF0RA_1LB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1RC_1RA0RE_1RF0LA_1RB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19718_09 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1LC_1LA0RC_1LF0LG_0LD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1RC_1RA0LC_1RF0RG_0RD0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19718_10 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1LC_1LA0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1RC_1RA0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19718_11 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RB_1LA0LE_0LF0RA_1LB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1LB_1RA0RE_0RF0LA_1RB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19718_12 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RB_1LA0LE_0LF0RF_1LB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1LB_1RA0RE_0RF0LF_1RB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19718_13 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RB_1LA0LE_0LF1RF_1LB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1LB_1RA0RE_0RF1LF_1RB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19718_14 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RB_1LA0LE_1LF0RA_1LB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1LB_1RA0RE_1RF0LA_1RB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
