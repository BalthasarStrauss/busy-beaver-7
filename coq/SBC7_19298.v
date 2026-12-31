(* SBC7_19298.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19298) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19298_00 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1LD_0LE0RC_1LF1LG_1LA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1RD_0RE0LC_1RF1RG_1RA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_19298_01 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1LD_0LE0RC_1LF1LG_1RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1RD_0RE0LC_1RF1RG_1LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19298_02 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1LD_1LE0RC_1LF0LG_0LB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1RD_1RE0LC_1RF0RG_0RB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19298_03 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1LD_1LE0RC_1LF1LG_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1RD_1RE0LC_1RF1RG_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19298_04 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1LD_1LE0RC_1LF1LG_1RB0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1RD_1RE0LC_1RF1RG_1LB0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19298_05 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1LD_1LE0RC_1RF1LG_---0RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1RD_1RE0LC_1LF1RG_---0LA_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19298_06 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LA1LD_0LB0LG_0RD0RF_1RE1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RE_1RA1RD_0RB0RG_0LD0LF_1LE1RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19298_07 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RA1LD_0LB0LG_0RD0RF_1RE1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RE_1LA1RD_0RB0RG_0LD0LF_1LE1RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19298_08 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RD0RC_1RE0LG_0RF1LG_1LA---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19298_09 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RD0RC_1RE0LG_1RF1LG_0LA---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19298_10 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RD0RC_1RE0LG_1RF1LG_1LD---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19298_11 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RF1LD_0RA0RF_---1LF_1LB1RG_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G F [1] [1] [0;1;1] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_19298_12 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RF1LD_0RA0RF_---1LF_1LB1RG_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G F [1] [1] [0;1;1] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19298_13 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA0RD_1LB1RE_1LA0RF_0LA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_0RA0LD_1RB1LE_1RA0LF_0RA0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_19298_14 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LE0LD_1LB0RG_0RA---_0RC1RG_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
