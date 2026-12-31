(* SBC7_15041.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15041) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15041_00 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RB0LD_1LE---_1RF0LF_0LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LB0RD_1RE---_1LF0RF_0RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15041_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RE1RD_1LA0RE_0RB0LF_1LA1LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_15041_02 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LB_1LE0LG_0RF---_1RG0LF_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15041_03 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LF0LD_1RE1LA_1RA1RC_1LG1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RF0RD_1LE1RA_1LA1LC_1RG1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15041_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LF0LD_1RE1LA_1RA1RC_1RC1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RF0RD_1LE1RA_1LA1LC_1LC1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15041_05 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0RD_0LG0LE_1LF---_1LB0RB_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0LD_0RG0RE_1RF---_1RB0LB_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15041_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA1RD_0RB0LE_0RF0LE_1LB1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15041_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RB0LD_0RE0LB_1RF---_0RB1LD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_15041_08 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RC0LD_1LE1LC_1RA1RE_0LG---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15041_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD0LB_0LA0RE_1RA0RG_0RD---_0LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15041_10 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD0LB_1LB0RE_1RA0RG_0RD1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15041_11 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD0LB_1RA0RE_0LF1RB_0RD1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_15041_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RF1LD_1RE1LE_1LC1LA_---1RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15041_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_---0LD_0LE1LG_1RF1RG_0RA1RE_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15041_14 : ~halts (TM_from_str "1RB0RF_1LC1LA_---0LD_1RE0LE_1RB0LA_0RG1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
