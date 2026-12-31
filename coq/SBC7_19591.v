(* SBC7_19591.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19591) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19591_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA0LD_1RE1LF_1RB0RA_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19591_01 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA0LD_1RE1LF_1RB0RE_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19591_02 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA0LD_1RE1LF_1RB0RG_0RF0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19591_03 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RF1RB_1LE0RC_0LA0RG_0LE1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0LF1LB_1RE0LC_0RA0LG_0RE1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19591_04 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA0LB_0RF0RE_1RD0RG_1RB0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19591_05 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RB_1LE0RC_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LB_1RE0LC_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19591_06 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RB_1LE0RC_0LA0RF_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LB_1RE0LC_0RA0LF_0RG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19591_07 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RB_1LE0RC_0LA1RF_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LB_1RE0LC_0RA1LF_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19591_08 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RC_0RE0LA_0RC0LF_0LG---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LC_0LE0RA_0LC0RF_0RG---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19591_09 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RC_0RE0LA_1RB0LF_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LC_0LE0RA_1LB0RF_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19591_10 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RC_0RE0LA_1RB0LF_0LG---_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LC_0LE0RA_1LB0RF_0RG---_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19591_11 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RC_0RE0LA_1RB0LF_0LG---_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LC_0LE0RA_1LB0RF_0RG---_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19591_12 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LE1RA_1RF0LC_0LD1LG_1RC1LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19591_13 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RB1RA_1RF0LE_1LC0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19591_14 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RB1RA_1RF0LE_1LC0LE_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
