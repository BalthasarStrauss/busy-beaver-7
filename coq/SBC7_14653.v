(* SBC7_14653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14653_00 : ~halts (TM_from_str "1RB0RC_1LC0LD_0LD0LB_0RE0RG_1RF0RC_1LC1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14653_01 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RE1LA_0LC1LB_1RF0RA_0RG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RD_1LE1RA_0RC1RB_1LF0LA_0LG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14653_02 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RE1RB_0LG1LB_0RF1RF_0RA1LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14653_03 : ~halts (TM_from_str "1RB0RC_1LC0LE_---1LD_1LA0LF_0RG0RF_1LG1RE_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14653_04 : ~halts (TM_from_str "1RB0RC_1LC0LE_---1LD_1LA0RG_0RG0RF_1LG1RE_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14653_05 : ~halts (TM_from_str "1RB0RC_1LC0LE_0LD0LB_0RA0RG_0RA1RF_1LE1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14653_06 : ~halts (TM_from_str "1RB0RC_1LC0LE_0LD0LB_0RA0RG_0RA1RF_1RD---_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14653_07 : ~halts (TM_from_str "1RB0RC_1LC0LE_0LD0LB_0RA0RG_0RC1RF_1RD---_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14653_08 : ~halts (TM_from_str "1RB0RC_1LC0LE_0LD0LB_0RA1LE_0RA1RF_1RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14653_09 : ~halts (TM_from_str "1RB0RC_1LC0LE_0LE0RD_0RG1LA_1RD0RF_0LG---_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14653_10 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RE0LD_1RE1RG_0RF0LA_0LA1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14653_11 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RG1LD_0RB1LE_0LF---_1RD0LA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_0LG1RD_0LB1RE_0RF---_1LD0RA_0RF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14653_12 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RE0LD_1LB1LG_0RF1RF_1LB0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LE0RD_1RB1RG_0LF1LF_1RB0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14653_13 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RE1LD_0LB0LG_0RD1RF_0LA1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LE1RD_0RB0RG_0LD1LF_0RA1LF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14653_14 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF0LD_0RA0LA_0LC1LE_1RG---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
