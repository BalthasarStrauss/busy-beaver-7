(* SBC7_15703.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15703) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15703_00 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0LE---_0RF1LF_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15703_01 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0LE---_1RB1LF_0LA0RB_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15703_02 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0LE---_1RB1LF_0LA0RB_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15703_03 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0LE0RB_0RF1LD_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15703_04 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0LE0RB_0RF1RF_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15703_05 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0LE0RB_1RB1RF_0LA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15703_06 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD0LE_1LC0RE_0LA1LF_0LG---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_1LD0RE_1RC0LE_0RA1RF_0RG---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_15703_07 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD0RA_0LE0LG_0LB1LF_0LA---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_1LD0LA_0RE0RG_0RB1RF_0RA---_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15703_08 : ~halts (TM_from_str "1RB1LD_0RC0LD_0LD0RG_1LE0RB_1RC1LF_1RA1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15703_09 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA1RA_1LF0RE_1LC0RF_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RD_1RA1LA_1RF0LE_1RC0LF_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15703_10 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA1RA_1LF0RE_1LC0RF_0LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RD_1RA1LA_1RF0LE_1RC0LF_0RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15703_11 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD0LE_0LA0RG_0RF---_1RA0LE_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15703_12 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD0LE_0LA0RG_0RF---_1RA1LB_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15703_13 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD0LE_0LA0RG_0RF---_1RA1RA_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15703_14 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD0LG_0LE0RA_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RD_1RD0RG_0RE0LA_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
