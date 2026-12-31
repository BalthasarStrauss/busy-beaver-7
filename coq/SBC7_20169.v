(* SBC7_20169.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20169) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20169_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA0LD_1LE0RB_0RF0LF_0LC0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0LA0RD_1RE0LB_0LF0RF_0RC0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20169_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA0LD_1LE0RB_0RF0LF_0LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0LA0RD_1RE0LB_0LF0RF_0RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20169_02 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RB1RD_---1LE_1LA0LE_1RG0LB_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20169_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RB1RD_---1LE_1LA0LE_1RG0LE_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_20169_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RG0RD_0LC1LE_0LF0LA_1LD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0LG0LD_0RC1RE_0RF0RA_1RD0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;0;1;0] [1] [1;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_20169_05 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RG0RD_0LC1LE_0LF0RE_1LD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0LG0LD_0RC1RE_0RF0LE_1RD0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;0;1;0] [1] [1;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_20169_06 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RG0RD_0LC1LE_0LF1RE_1LD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0LG0LD_0RC1RE_0RF1LE_1RD0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;0;1;0] [1] [1;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_20169_07 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RG0RD_0LC1LE_0LF1RF_1LD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0LG0LD_0RC1RE_0RF1LF_1RD0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;0;1;0] [1] [1;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20169_08 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LA0RD_---1LE_1LC0LB_1RB1RG_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RA0LD_---1RE_1RC0RB_1LB1LG_1LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=011010 d1=101010 d1a=- *)
Lemma sbc7_20169_09 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LB_0RA0RE_1RF0LE_0RC1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C C E [1] [0] [0;1;0;1] [0] [0;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20169_10 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1LC_1RE0LC_0LF0RA_0RG0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20169_11 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1LC_1RE0LC_0LG0RA_0RE0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20169_12 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1LC_1RE0LC_0RA0RA_0RE0LG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20169_13 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1LC_1RE0LC_0RA0RA_0RE1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20169_14 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1LC_1RE0LC_0RA0RA_1RG0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
