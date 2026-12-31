(* SBC7_14314.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14314) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14314_00 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RE1LD_1LB0LC_1RF1LA_1RA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LE1RD_1RB0RC_1LF1RA_1LA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14314_01 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RE1RD_0RE---_1LF1RA_0LA---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14314_02 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RE1RD_0RE---_1LF1RA_0LA0LA_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14314_03 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RE1RD_0RE---_1LF1RA_0LA0RG_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14314_04 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RE1RD_0RE---_1LF1RA_0RA0LA_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14314_05 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RE1RD_0RE0RF_1LF1RA_0LA---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14314_06 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RF1RD_0LE---_0LA1RC_1LE1RA_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14314_07 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RF1RD_0LE---_0LA1RC_1LE1RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14314_08 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RD1LA_1LE0LG_0RC0LF_1RB---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_1LD1RA_1RE0RG_0LC0RF_1LB---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14314_09 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RE0LD_1LA---_0RF0RF_1LB0RA_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_1LE0RD_1RA---_0LF0LF_1RB0LA_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_14314_10 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RE1LD_1LB1LE_1RF0LG_1RD1RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_1LE1RD_1RB1RE_1LF0RG_1LD1LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14314_11 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1RD_0RE0RF_1LF1RA_0LA---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14314_12 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LA1RD_0RE---_0RF0RB_1LB1RE_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14314_13 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LD1RD_0RE0RF_1LF1RA_0LA---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14314_14 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LD1RD_0RE0RF_1LF1RA_0LA---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
