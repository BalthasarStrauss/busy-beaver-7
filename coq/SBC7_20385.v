(* SBC7_20385.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20385) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20385_00 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_1LC0LD_0RF0RE_1RA1LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20385_01 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RA0LD_0LE0LF_1LF0RC_0LC0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0LA0RD_0RE0RF_1RF0LC_0RC0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20385_02 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF0LD_1LE0RC_0LC0LB_0RA0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LF0RD_1RE0LC_0RC0RB_0LA0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20385_03 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF0LD_1LE0RC_0LC0LB_0RA0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LF0RD_1RE0LC_0RC0RB_0LA0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20385_04 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF0LD_1LE1RG_0LC0LB_0RA0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1LF0RD_1RE1LG_0RC0RB_0LA0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20385_05 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF1LD_1RD0LE_1LC0LE_1RA0RF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20385_06 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF1LD_1RE0LE_1LC0LE_1RA0RF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20385_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_---1LA_0RA1LE_1RE0LF_1RD1LF_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20385_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF0LD_1RA1LE_0RE0LB_0RD---_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20385_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF0RB_1RE0LB_0RB0LA_0RD1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_20385_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA0LD_1RE1LF_1RB0RA_0RF0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20385_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA0LD_1RE1LF_1RB0RA_0RF0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20385_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA0LD_1RE1LF_1RB0RA_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20385_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA0LD_1RE1LF_1RB0RE_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20385_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RA1LE_0RE0LB_---1RB_1LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
