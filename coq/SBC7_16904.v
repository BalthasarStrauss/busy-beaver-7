(* SBC7_16904.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16904) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16904_00 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0RB_0RF0LB_0LA0LD_0LA1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16904_01 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA1LD_1LG0RE_0LF1RC_0RD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA1RD_1RG0LE_0RF1LC_0LD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16904_02 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD---_0RF1RE_0LB0RA_1RA0LG_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16904_03 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD1RE_1RF1LC_---0LD_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16904_04 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_0LB0RC_0LB1LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16904_05 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_0LB0RC_0LB1LF_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16904_06 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_0LB0RC_0LB1LF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16904_07 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_0LB0RC_0LB1LF_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16904_08 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_0LB0RC_0RF1LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16904_09 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_0LF0RC_0LB1LF_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16904_10 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_1LF0RC_0LB1LF_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16904_11 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_1LF0RC_0LB1LF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16904_12 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_1RF0RC_0LB1LF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16904_13 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD0LG_1LE0RE_0LB1LC_0LC1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RF_0LD0RG_1RE0LE_0RB1RC_0RC1LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16904_14 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD0RG_0LE---_1RF1LE_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
