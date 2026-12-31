(* SBC7_18980.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18980) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18980_00 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA---_0RF0LE_1LF0LC_1LG0RG_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA---_0LF0RE_1RF0RC_1RG0LG_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_18980_01 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD---_0RB0RE_0LG0LF_1LE1LE_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18980_02 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD0LD_1RE1LF_1LA0LF_0LC0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18980_03 : ~halts (TM_from_str "1RB0RD_1RC1LA_0LB---_1RG0LE_1LF1RA_0RE1LD_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18980_04 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LD0RE_1LB0LC_0RB0RF_1RE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18980_05 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LD0RE_1LB0LC_0RB0RF_1RE1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_18980_06 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LA0RE_0RF0LE_1LD1RA_0LB1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18980_07 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LD0LF_1LF1RE_0RD1LA_0LB1RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0RD0RF_1RF1LE_0LD1RA_0RB1LG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18980_08 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD0LA_1LE0RF_0LB0LF_0LB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD0RA_1RE0LF_0RB0RF_0RB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18980_09 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LA1RG_0RC0LE_1LF---_0LA1LA_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18980_10 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD---_1RA0RE_0LF1RA_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18980_11 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA---_1RA0RE_0LF1RA_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18980_12 : ~halts (TM_from_str "1RB0RD_1RC1LF_0LD0LD_0LB1RE_0RF0LC_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0RD0RD_0RB1LE_0LF0RC_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18980_13 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE0RE_0LB1RC_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE0LE_0RB1LC_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18980_14 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD0RD_0LB1RE_0RC0LD_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD0LD_0RB1LE_0LC0RD_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
