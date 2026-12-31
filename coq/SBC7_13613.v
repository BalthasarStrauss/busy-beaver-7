(* SBC7_13613.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13613) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13613_00 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RF1RD_0RE0LG_1LF1RA_0LA---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13613_01 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RF1RD_0RE0LG_1LF1RA_0LA---_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13613_02 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RG1LA_1LE0RF_1LA0LA_1RB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LG1RA_1RE0LF_1RA0RA_1LB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13613_03 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RG1LA_1LE0RF_1LA0LF_1RB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LG1RA_1RE0LF_1RA0RF_1LB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13613_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_---0LD_1LA1RD_1RF1RB_1RA0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13613_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_---1LD_1LE1LG_1RF1LA_1LC0RE_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_---1RD_1RE1RG_1LF1RA_1RC0LE_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13613_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_---1LD_1LE1LG_1RF1LA_1LC0RE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_---1RD_1RE1RG_1LF1RA_1RC0LE_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13613_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LA1RD_0RE0LD_1RF---_1LG0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13613_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LA1RD_0RE1RC_1RF---_1LG0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13613_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LA1RD_0RE1RC_1RF---_1LG0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13613_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LA1RD_0RE1RF_1RF---_1LG0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13613_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LA1RD_0RE1RF_1RF---_1LG0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13613_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LA1RD_0RE1RG_1RF---_1LG0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13613_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LA1RD_0RE1RG_1RF---_1LG0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13613_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LF1RD_1RE1RC_0RC1LF_1RG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
