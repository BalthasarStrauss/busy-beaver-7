(* SBC7_14712.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14712) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14712_00 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD1LA_0LG1LE_---0LF_1LC0RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14712_01 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD1LA_0LG1LE_---0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14712_02 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD1LA_0LG1LE_---0LF_1LC0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14712_03 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD1LA_1RB1LE_---0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14712_04 : ~halts (TM_from_str "1RB0RC_1RC1RG_0RD0RA_1RE0LF_1RF0RA_1LD1LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14712_05 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0LF_1LF1LE_0LC0LD_0RF1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0RF_1RF1RE_0RC0RD_0LF1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14712_06 : ~halts (TM_from_str "1RB0RC_1RC1RG_1RD0LE_1LC0RF_0RD1LF_1RA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14712_07 : ~halts (TM_from_str "1RB0RD_0LB0LC_0RD0LF_1RE0LA_1LC1RG_1LD---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_0LD0RF_1LE0RA_1RC1LG_1RD---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14712_08 : ~halts (TM_from_str "1RB0RD_0LB0RC_0LD0RA_1RE1LF_1LE1LD_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0LC_0RD0LA_1LE1RF_1RE1RD_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_14712_09 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LF_1RE0LA_1RF0RG_0RB0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RF_1LE0RA_1LF0LG_0LB0RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14712_10 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD0LG_1RE0LA_1LF0RE_1RD0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1RD0RG_1LE0RA_1RF0LE_1LD0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_14712_11 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD1LF_1RA0RE_0LC1LD_0LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1RD1RF_1LA0LE_0RC1RD_0RG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14712_12 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14712_13 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14712_14 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RA0LF_1RE---_1RB0RG_0LE0RC_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LA0RF_1LE---_1LB0LG_0RE0LC_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
