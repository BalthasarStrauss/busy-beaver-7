(* SBC7_13820.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13820) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13820_00 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF0RD_0RF0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF0LD_0LF0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13820_01 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF0RD_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF0LD_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13820_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF0RD_1LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF0LD_1RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13820_03 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF0RD_1LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF0LD_1RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13820_04 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF1LG_0RE0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF1RG_0LE0RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_13820_05 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF1LG_0RE1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF1RG_0LE1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13820_06 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF1LG_0RE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF1RG_0LE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13820_07 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF1LG_0RF1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF1RG_0LF1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13820_08 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LD1LA_1RE1LF_0RB0LG_0LA0RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RD1RA_1LE1RF_0LB0RG_0RA0LF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13820_09 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LD1LA_1RE1LF_0RB0LG_0LA1RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RD1RA_1LE1RF_0LB0RG_0RA1LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13820_10 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LA_1LE0RC_1LF1LG_1LA1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RA_1RE0LC_1RF1RG_1RA1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13820_11 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LA_1RA0RF_0LF1LG_1LC0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13820_12 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LC_1LE0RC_1LF1LG_0RE0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RC_1RE0LC_1RF1RG_0LE0RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13820_13 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RD0RC_0RE---_1LF1RG_0LG0RA_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13820_14 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RD0RD_0RE---_1LF1RG_0LG0RA_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
